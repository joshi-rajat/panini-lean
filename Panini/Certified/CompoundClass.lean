import Panini.RuleExact
import Panini.Batch.B018
import Panini.Batch.B019

/-!
# Compound decisions at the two-member formation step

All queries use grammatical supports *before* loss of suP. Even an
indeclinable has a nominal analysis at this step. A later process may
remove endings, change the order, introduce a samāsānta or apply sandhi.
Here a compound is an ordered pair of original analyses with a compound
designation. The order is that of the stated members of the construction.
The free alternative retains the two separate supports in their argument
slots, without prescribing sentence order.

The input supplies the semantic dependencies of distinct tokens. An edge
represents a relationship in the intended unified sense of the two
supports (including via an understood action), not mere adjacency or
independent connections to the same sentence verb. This is the supplied
sāmarthya analysis under 2.1.1. The rules here require two subantas in
the sense of 2.1.4. The separate extension to verbal combinations does
not enter these particular rules. The caller supplies disambiguated
lexical citations, grammatical formations and contextual senses. No test
relies on an arbitrary surface substring. The grammar of upstream case
assignment is separate. Explicit case restrictions of these rules are
tested against the actual suP slots.

We follow the Kāśikā. The Sanskrit Documents URLs combine the project's
2.1.11 and 2.1.12 on page 2.1.11. Subsequent pages in this pāda are
numbered one lower. Rule numbers in this file use tools/sutras.tsv.
The Puṣpā edition follows the project's division.

* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.1.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.4.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.5.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.11.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.21.htm
-/

namespace Panini.Certified.CompoundClass
open Batch
open B018 (Word Dependencies)
open B019 (Kind)

inductive Formation where
  | anc | kta | yat | nyat | otherKrtya | other
  deriving DecidableEq, Repr

/-- Semantic classes of the referents. A list permits overlapping
categories. River includes the common noun for a river. The two lineage
classes denote actual members of a succession, not just any teacher
or any animate being. -/
inductive Feature where
  | indeclinable | karmapravacaniya | numeral | landmark | teachingLine | birthLine | river
  | time | quality | deficiency | anna | bhaksya
  deriving DecidableEq, Repr

inductive Sense where
  | resemblance | definiteQuantity | smallAmount
  | inclusiveLimit | exclusiveLimit | facing | proximity | lengthwise
  | aggregate | externalReferent | reproach | byOneself | halfDone | other
  deriving DecidableEq, Repr

inductive Role where
  | agent | instrument | other
  deriving DecidableEq, Repr

inductive Evaluation where
  | praise | censure | neutral
  deriving DecidableEq, Repr

inductive Process where
  | seasonFood | mixIngredient | other
  deriving DecidableEq, Repr

structure Analysis where
  x : Word
  y : Word
  links : Dependencies
  left : List Feature := []
  right : List Feature := []
  firstForm : Formation := .other
  lastForm : Formation := .other
  sense : Sense := .other
  isName : Bool := false
  /-- The temporal partition records presence of the property throughout
  each successive part, or absence for at least part of that interval. -/
  intervals : List Bool := []
  /-- Causal dependencies between the denotations of the tokens. -/
  causes : Dependencies := []
  role : Role := .other
  purpose : Evaluation := .neutral
  figurative : Bool := false
  process : Process := .other

inductive Result where
  | joined (kind : Kind) (first second : Word)
  | free (a b : Word)
  deriving DecidableEq, Repr

structure Query where
  use : Analysis
  out : Result

def related (a : Analysis) : Bool :=
  B018.linked a.links a.x a.y && (B018.nominalRow a.x).isSome &&
    (B018.nominalRow a.y).isSome

def supported (a : Analysis) : Prop :=
  a.x.token ≠ a.y.token ∧
  ((a.y.token, a.x.token) ∈ a.links ∨ (a.x.token, a.y.token) ∈ a.links) ∧
  (∃ i, a.x.ending = .sup i) ∧ (∃ j, a.y.ending = .sup j)

theorem related_iff (a : Analysis) : related a = true ↔ supported a := by
  simp only [related, B018.linked, Bool.and_eq_true, decide_eq_true_eq,
    B018.nominalRowExists, supported, and_assoc]
  rw [or_comm]

/-- The row index is zero-based. The specification uses case-number
triplets in the original 21-member enumeration. -/
def hasRow (w : Word) (r : Fin 7) := (B018.nominalRow w == some r)

def triplet (w : Word) (r : Fin 7) : Prop :=
  ∃ i, w.ending = .sup i ∧ 3 * r.val ≤ i.val ∧ i.val < 3 * r.val + 3

theorem row_iff (w : Word) (r : Fin 7) : hasRow w r = true ↔ triplet w r := by
  rcases w with ⟨t, s, e⟩
  cases e with
  | sup i =>
    simp [hasRow, triplet, B018.nominalRowSup, B018.caseAt]
    rw [Fin.ext_iff]
    change i.val / 3 = r.val ↔ _
    omega
  | _ => simp [hasRow, triplet, B018.nominalRow, B018.classify]

inductive Pattern where
  | fixedAv | freeAv | fixedTat | freeTat
  deriving DecidableEq

def combine (a : Analysis) : B019.Form → Result
  | .joined k => .joined k a.x a.y
  | .phrase => .free a.x a.y

def alternatives (p : Pattern) (a : Analysis) : List Result :=
  let fs := match p with
    | .fixedAv => [B019.Form.joined .avyayibhava]
    | .freeAv => B019.options .avyayibhava true
    | .fixedTat => B019.options .tatpurusa true .reproach
    | .freeTat => B019.options .tatpurusa true
  fs.map (combine a)

/-- Local choices. An inapplicable rule never contributes even a free
phrase event. A different rule may license an independent construction. -/
def generate (p : Pattern) (f : Analysis → Bool) (a : Analysis) : List Result :=
  if related a && f a then alternatives p a else []

def run (p : Pattern) (f : Analysis → Bool) (q : Query) : Bool :=
  decide (q.out ∈ generate p f q.use)

def outcome (p : Pattern) (q : Query) : Prop :=
  match q.out with
  | .joined k left right =>
    left = q.use.x ∧ right = q.use.y ∧
      ((k = .avyayibhava ∧ (p = .fixedAv ∨ p = .freeAv)) ∨
       (k = .tatpurusa ∧ (p = .fixedTat ∨ p = .freeTat)))
  | .free left right =>
    left = q.use.x ∧ right = q.use.y ∧ (p = .freeAv ∨ p = .freeTat)

def spec (p : Pattern) (s : Analysis → Prop) (q : Query) : Prop :=
  supported q.use ∧ s q.use ∧ outcome p q

private theorem alternatives_iff (p : Pattern) (q : Query) :
    q.out ∈ alternatives p q.use ↔ outcome p q := by
  rcases q with ⟨a, r⟩
  cases p <;> cases r <;> simp [alternatives, B019.options, combine, outcome,
    and_comm, and_left_comm, and_assoc]

theorem correspondence (p : Pattern) (f : Analysis → Bool) (s : Analysis → Prop)
    (hf : ∀ a, f a = true ↔ s a) (q : Query) :
    run p f q = true ↔ spec p s q := by
  rw [run, decide_eq_true_eq, generate, spec, ← related_iff, ← hf, ← alternatives_iff]
  by_cases h : related q.use = true <;> by_cases he : f q.use = true <;> simp [h, he]

private def pair (x y : String) (i j : B018.Sup) : Analysis :=
  { x := ⟨1, x, .sup i⟩, y := ⟨2, y, .sup j⟩, links := [(2,1)] }

private def av (a : Analysis) : Query := ⟨a, .joined .avyayibhava a.x a.y⟩
private def tat (a : Analysis) : Query := ⟨a, .joined .tatpurusa a.x a.y⟩
private def separate (a : Analysis) : Query := ⟨a, .free a.x a.y⟩
/-!
## Avyayībhāva

Canonical IAST stems identify the cited words in their relevant lexical
uses. The first three rules precede the vibhāṣā heading. For 2.1.9 the
particle is the second member. The renewed sup drops the requirement
that the first member be an indeclinable.
-/

def particle (a : Analysis) (name : String) :=
  a.left.contains .indeclinable && a.x.stem == name

def how (a : Analysis) := particle a "yathā" && a.sense != .resemblance

def howSpec (a : Analysis) :=
  Feature.indeclinable ∈ a.left ∧ a.x.stem = "yathā" ∧ a.sense ≠ .resemblance

private def indecl (x y : String) (sense : Sense) (j : B018.Sup := 0) : Analysis :=
  { pair x y 0 j with left := [.indeclinable], sense := sense }

-- coverage: 2.1.7 | exactHow | Form a fixed avyayībhāva with first yathā in non-similarity uses, excluding comparison.
-- reading: 2.1.7 | exactHow | Kāśikā treats the statement as excluding similarity even though it is among the senses of yathā | Related nominal supports, indeclinable identity, intended sense and proposed construction | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.7.htm
theorem exactHow : RuleExact "2.1.7" (run .fixedAv how) (spec .fixedAv howSpec) := by
  refine ⟨correspondence _ _ _ ?_, ⟨av (indecl "yathā" "vṛddha" .other), by decide⟩,
    ⟨av (indecl "yathā" "devadatta" .resemblance), by decide⟩⟩
  intro a
  simp [how, howSpec, particle, and_assoc]

def quantity (a : Analysis) :=
  particle a "yāvat" && match a.sense with | .definiteQuantity => true | _ => false

def quantitySpec (a : Analysis) :=
  Feature.indeclinable ∈ a.left ∧ a.x.stem = "yāvat" ∧ a.sense = .definiteQuantity

-- coverage: 2.1.8 | exactQuantity | First yāvat circumscribing a definite quantity forms a fixed avyayībhāva.
-- reading: 2.1.8 | exactQuantity | Kāśikā construes avadhāraṇa as determination of extent, excluding indefinite correlation | Two nominal analyses, semantic linkage, particle identity and meaning | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.8.htm
theorem exactQuantity : RuleExact "2.1.8" (run .fixedAv quantity) (spec .fixedAv quantitySpec) := by
  refine ⟨correspondence _ _ _ ?_, ⟨av (indecl "yāvat" "amatra" .definiteQuantity), by decide⟩,
    ⟨av (indecl "yāvat" "vṛtta" .other), by decide⟩⟩
  intro a
  cases hs : a.sense <;> simp [quantity, quantitySpec, particle, hs]

def little (a : Analysis) :=
  a.right.contains .indeclinable && a.y.stem == "prati" && decide (a.sense = .smallAmount)

def littleSpec (a : Analysis) :=
  Feature.indeclinable ∈ a.right ∧ a.y.stem = "prati" ∧ a.sense = .smallAmount

private def small : Analysis :=
  { pair "śāka" "prati" 0 0 with right := [.indeclinable], sense := .smallAmount }

-- coverage: 2.1.9 | exactLittle | Form a fixed avyayībhāva with prati second in the sense of a small amount of the first member.
-- reading: 2.1.9 | exactLittle | Kāśikā reads mātrā as a little and the repeated sup as dropping the first-member avyaya requirement | Linked supports and the meaning and identity of the second particle | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.9.htm
theorem exactLittle : RuleExact "2.1.9" (run .fixedAv little) (spec .fixedAv littleSpec) := by
  refine ⟨correspondence _ _ _ ?_, ⟨av small, by decide⟩,
    ⟨⟨small, .joined .avyayibhava small.y small.x⟩, by decide⟩⟩
  intro a
  simp [little, littleSpec, and_assoc]

/-- For apa and pari we follow the Nyāsa's distinction of the
karmapravacanīya pair from the gati uses that form tatpuruṣa under
2.2.18. An añc formation is identified before final-sound changes. -/
def outside (a : Analysis) :=
  hasRow a.y 4 &&
    (decide (a.firstForm = .anc) || a.x.stem == "bahis" ||
      (a.left.contains .karmapravacaniya && ["apa", "pari"].contains a.x.stem))

def outsideSpec (a : Analysis) : Prop :=
  triplet a.y 4 ∧ (a.firstForm = .anc ∨ a.x.stem = "bahis" ∨
    (.karmapravacaniya ∈ a.left ∧ (a.x.stem = "apa" ∨ a.x.stem = "pari")))

-- coverage: 2.1.12 | exactOutside | The four first-member classes allow both avyayībhāva and free construction with an ablative.
-- reading: 2.1.12 | exactOutside | Kāśikā and Nyāsa on apa, pari, bahis and añc formations under vibhāṣā, combined on the source page | Lexical identity, particle function, derivational origin, linked supports with suP and proposed analysis | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.11.htm
-- connects: Panini.Batch.B018 | Panini.Batch.B019 | exactOutside | Original triplet and dependency checks control both branches of the optional formation.
theorem exactOutside : RuleExact "2.1.12" (run .freeAv outside) (spec .freeAv outsideSpec) := by
  refine ⟨correspondence _ _ _ ?_, ⟨separate (pair "bahis" "grāma" 0 12), by decide⟩,
    ⟨av (pair "bahis" "grāma" 0 3), by decide⟩⟩
  intro a
  simp [outside, outsideSpec, row_iff, or_assoc]

def boundary (a : Analysis) :=
  hasRow a.y 4 && particle a "ā" && [Sense.exclusiveLimit, .inclusiveLimit].contains a.sense

def boundarySpec (a : Analysis) :=
  triplet a.y 4 ∧ .indeclinable ∈ a.left ∧ a.x.stem = "ā" ∧
  (a.sense = .exclusiveLimit ∨ a.sense = .inclusiveLimit)

-- coverage: 2.1.13 | exactBoundary | Optional āṅ with the ablative expresses an inclusive or exclusive limit.
-- reading: 2.1.13 | exactBoundary | Kāśikā carries pañcamī and vibhāṣā into both maryādā and abhividhi | Lexical āṅ cited as ā without the marker, limit interpretation and linked suP supports | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.12.htm
theorem exactBoundary : RuleExact "2.1.13" (run .freeAv boundary) (spec .freeAv boundarySpec) := by
  refine ⟨correspondence _ _ _ ?_, ⟨av (indecl "ā" "kumāra" .inclusiveLimit 14), by decide⟩,
    ⟨av (indecl "ā" "kumāra" .other 14), by decide⟩⟩
  intro a
  simp [boundary, boundarySpec, row_iff, particle, and_assoc]

/-- Lakṣaṇa and the intended relation to it are independent tests.
The partner is a semantically functioning landmark in this construction.
None of these three local rules carries the preceding ablative. -/
def landmark (ps : List String) (s : Sense) (a : Analysis) :=
  a.left.contains .indeclinable && a.right.contains .landmark &&
    ps.contains a.x.stem && decide (a.sense = s)

def landmarkSpec (p : String → Prop) (s : Sense) (a : Analysis) : Prop :=
  .indeclinable ∈ a.left ∧ .landmark ∈ a.right ∧ p a.x.stem ∧ a.sense = s

private def point (x y : String) (s : Sense) :=
  { indecl x y s 3 with right := [Feature.landmark] }

-- coverage: 2.1.14 | exactFacing | Abhi and prati in directed approach to a landmark license the compound and free alternative.
-- reading: 2.1.14 | exactFacing | Kāśikā distinguishes a marking object from a mere destination and requires ābhimukhya | Linked nominal supports, landmark role, direction and particle identity | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.13.htm
theorem exactFacing : RuleExact "2.1.14" (run .freeAv (landmark ["abhi","prati"] .facing)) (spec .freeAv (landmarkSpec (fun p => p = "abhi" ∨ p = "prati") .facing)) := by
  refine ⟨correspondence _ _ _ ?_, ⟨av (point "abhi" "agni" .facing), by decide⟩,
    ⟨av (indecl "prati" "srughna" .facing 3), by decide⟩⟩
  intro a
  simp [landmark, landmarkSpec, and_assoc]

-- coverage: 2.1.15 | exactProximity | Proximity expressed by anu with a landmark includes a free alternative.
-- reading: 2.1.15 | exactProximity | Kāśikā reads samayā as proximity and the repetition after 2.1.6 as granting optionality | Particle, semantic landmark and relation, linked supports and proposed outcome | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.14.htm
theorem exactProximity : RuleExact "2.1.15" (run .freeAv (landmark ["anu"] .proximity)) (spec .freeAv (landmarkSpec (· = "anu") .proximity)) := by
  refine ⟨correspondence _ _ _ ?_, ⟨separate (point "anu" "vana" .proximity), by decide⟩,
    ⟨av (point "anu" "vṛkṣa" .other), by decide⟩⟩
  intro a
  simp [landmark, landmarkSpec, and_assoc]

-- coverage: 2.1.16 | exactExtent | Anu indicating extent along the length of the reference landmark permits either construction.
-- reading: 2.1.16 | exactExtent | Kāśikā carries anu and lakṣaṇa forward and interprets āyāma as length | Linked supports, particle, landmark function and lengthwise relation | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.15.htm
theorem exactExtent : RuleExact "2.1.16" (run .freeAv (landmark ["anu"] .lengthwise)) (spec .freeAv (landmarkSpec (· = "anu") .lengthwise)) := by
  refine ⟨correspondence _ _ _ ?_, ⟨av (point "anu" "gaṅgā" .lengthwise), by decide⟩,
    ⟨av (point "anu" "gaṅgā" .proximity), by decide⟩⟩
  intro a
  simp [landmark, landmarkSpec, and_assoc]
/-!
### Three branches at pāra and madhya

The special vā preserves the genitive tatpuruṣa as well. It puts the
genitive support first and leaves pāra or madhya unchanged. The general
vibhāṣā contributes the free analysis. Only the avyayībhāva branch
introduces the special e-form in first position.
-/

def bankForms (a : Analysis) : List Result :=
  if related a && hasRow a.y 5 && ["pāra", "madhya"].contains a.x.stem then
    let changed := String.mk (a.x.stem.data.dropLast ++ ['e'])
    [.joined .avyayibhava { a.x with stem := changed } a.y,
     .joined .tatpurusa a.y a.x, .free a.x a.y]
  else []

def site (q : Query) := decide (q.out ∈ bankForms q.use)

def siteSpec (q : Query) : Prop :=
  supported q.use ∧ triplet q.use.y 5 ∧
  ∃ special, ((q.use.x.stem = "pāra" ∧ special = "pāre") ∨
              (q.use.x.stem = "madhya" ∧ special = "madhye")) ∧
     (q.out = .free q.use.x q.use.y ∨ q.out = .joined .tatpurusa q.use.y q.use.x ∨
      q.out = .joined .avyayibhava { q.use.x with stem := special } q.use.y)

private def bank := pair "pāra" "gaṅgā" 0 15

-- coverage: 2.1.18 | exactBank | A genitive partner allows the e-form compound, the reverse genitive tatpuruṣa and the uncombined phrase.
-- reading: 2.1.18 | exactBank | Kāśikā and Nyāsa distinguish the local vā from the general vibhāṣā and prescribe e only in the avyayībhāva | Canonical pāra or madhya citation and linked nominal supports with proposed order and form | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.17.htm
theorem exactBank : RuleExact "2.1.18" site siteSpec := by
  refine ⟨?_, ⟨⟨bank, .joined .avyayibhava { bank.x with stem := "pāre" } bank.y⟩, by decide⟩,
    ⟨av bank, by decide⟩⟩
  intro q
  rw [site, decide_eq_true_eq, bankForms, siteSpec]
  by_cases ha : q.use.x.stem = "pāra"
  · have h : String.mk ("pāra".data.dropLast ++ ['e']) = "pāre" := by decide
    simp [ha, h, ← related_iff, ← row_iff, apply_ite, and_assoc,
      or_assoc, or_comm, or_left_comm]
  by_cases hb : q.use.x.stem = "madhya"
  · have h : String.mk ("madhya".data.dropLast ++ ['e']) = "madhye" := by decide
    simp [hb, h, ← related_iff, ← row_iff, apply_ite, and_assoc,
      or_assoc, or_comm, or_left_comm]
  · simp [ha, hb]

example : site ⟨bank, .joined .tatpurusa bank.y bank.x⟩ = true ∧
    site (separate bank) = true ∧ site (tat bank) = false := by decide

def lineage (a : Analysis) :=
  a.left.contains .numeral && a.right.any fun k => match k with
    | .teachingLine | .birthLine => true
    | _ => false

def lineageSpec (a : Analysis) : Prop :=
  .numeral ∈ a.left ∧ (.teachingLine ∈ a.right ∨ .birthLine ∈ a.right)

private def sages : Analysis :=
  { pair "tri" "muni" 2 2 with left := [.numeral], right := [.teachingLine] }

-- coverage: 2.1.19 | exactLineage | A numeral with a member of a teaching or birth succession licenses the avyayībhāva and free expression.
-- reading: 2.1.19 | exactLineage | Kāśikā understands vaṃśa as a continuous succession of living beings by instruction or birth | Linked supports, numerical use and referent's lineage membership | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
theorem exactLineage : RuleExact "2.1.19" (run .freeAv lineage) (spec .freeAv lineageSpec) := by
  refine ⟨correspondence _ _ _ ?_, ⟨av sages, by decide⟩,
    ⟨av { sages with right := [] }, by decide⟩⟩
  intro a
  simp only [lineage, Bool.and_eq_true, List.contains_iff, List.any_eq_true, lineageSpec]
  apply and_congr_right'
  constructor
  · rintro ⟨k, h, hk⟩
    cases k <;> first | contradiction | simp [h]
  · rintro (h|h) <;> exact ⟨_, h, rfl⟩

def collect (a : Analysis) :=
  (a.sense == .aggregate && a.left.contains .numeral) && a.right.contains .river

def collectSpec (a : Analysis) : Prop :=
  .numeral ∈ a.left ∧ .river ∈ a.right ∧ a.sense = .aggregate

private def rivers : Analysis :=
  { pair "sapta" "gaṅgā" 2 2 with left := [.numeral], right := [.river], sense := .aggregate }

-- coverage: 2.1.20 | exactCollect | The collective reading of a numeral with a river-denoting word licenses an optional avyayībhāva.
-- reading: 2.1.20 | exactCollect | Kāśikā retains saṅkhyā and requires samāhāra, with nadī covering river expressions | Related subantas, numerical and river denotations and aggregate sense | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.19.htm
theorem exactCollect : RuleExact "2.1.20" (run .freeAv collect) (spec .freeAv collectSpec) := by
  refine ⟨correspondence _ _ _ ?_, ⟨av rivers, by decide⟩, ⟨tat rivers, by decide⟩⟩
  intro a
  simp [collect, collectSpec, and_comm, and_left_comm, and_assoc]

def riverName (a : Analysis) :=
  a.isName && a.sense == .externalReferent && a.right.contains .river

def nameSpec (a : Analysis) : Prop :=
  .river ∈ a.right ∧ a.isName = true ∧ a.sense = .externalReferent

private def nameRiver : Analysis :=
  { pair "unmatta" "gaṅgā" 0 0 with right := [.river], sense := .externalReferent, isName := true }

-- coverage: 2.1.21 | exactRiverName | An external referent named with a river term requires a compound, without a numeral condition.
-- reading: 2.1.21 | exactRiverName | Kāśikā drops saṅkhyā and treats naming as obligatory despite the vibhāṣā heading | Linked nominal supports, river denotation, external reference and proper-name use | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.20.htm
theorem exactRiverName : RuleExact "2.1.21" (run .fixedAv riverName) (spec .fixedAv nameSpec) := by
  refine ⟨correspondence _ _ _ ?_, ⟨av nameRiver, by decide⟩,
    ⟨separate nameRiver, by decide⟩⟩
  intro a
  simp [riverName, nameSpec, and_comm, and_left_comm, and_assoc]
/-! ## Additional designation of a dvigu

The subject is a previously analysed expression with its designations.
We test the whole resulting set of labels. The representation is
extensional, so label order and multiplicity have no force. A numeral
by itself is not the upstream dvigu designation.
-/

inductive Label where
  | dvigu | tatpurusa | other (tag : String)
  deriving DecidableEq

structure Labelling where
  prior : List Label
  after : List Label

def contain (l r : List Label) := l.all r.contains

def addClass (q : Labelling) :=
  let extended := Label.tatpurusa :: q.prior
  q.prior.contains .dvigu && contain extended q.after && contain q.after extended

def classSpec (q : Labelling) : Prop :=
  .dvigu ∈ q.prior ∧ ∀ k : Label, k ∈ q.after ↔ k ∈ q.prior ∨ k = .tatpurusa

-- coverage: 2.1.23 | exactDvigu | Add tatpuruṣa to dvigu while preserving dvigu itself and all the other previous designations.
-- reading: 2.1.23 | exactDvigu | Kāśikā understands ca as securing the tatpuruṣa designation for dvigu compounds too | Grammatical labels of the expression before this rule and proposed full resulting set | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.22.htm
theorem exactDvigu : RuleExact "2.1.23" addClass classSpec := by
  refine ⟨?_, ⟨⟨[.dvigu], [.dvigu, .tatpurusa]⟩, by decide⟩,
    ⟨⟨[.dvigu], [.tatpurusa]⟩, by decide⟩⟩
  intro q
  simp only [addClass, contain, Bool.and_eq_true, List.all_eq_true, List.contains_iff,
    List.mem_cons, classSpec, and_assoc]
  apply and_congr_right'
  constructor
  · rintro ⟨ha, hb⟩ k
    exact ⟨fun hk => (hb k hk).symm, fun hk => ha k hk.symm⟩
  · intro h
    exact ⟨fun k hk => (h k).mpr hk.symm, fun k hk => ((h k).mp hk).symm⟩

/-! ## Tatpuruṣa under 2.1.22

A derivational suffix is identified through the nominal history, even
with a preverb or a subsequent feminine suffix. This includes kta in
a prefixed participle. In svayam and sāmi the accusative of 2.1.24 does
not constrain the indeclinable. It applies to the ordinary nominal
khaṭvā and time words. For khaṭvā the intended reproach is conveyed
by the compound itself. A literal bed with another possible ground for
compounding is outside that reproach grant.
-/

def reflexive (a : Analysis) :=
  particle a "svayam" && a.sense == .byOneself && a.lastForm == .kta

def reflexiveSpec (a : Analysis) : Prop :=
  .indeclinable ∈ a.left ∧ a.x.stem = "svayam" ∧ a.sense = .byOneself ∧ a.lastForm = .kta

private def selfWashed : Analysis :=
  { indecl "svayam" "dhauta" .byOneself 1 with lastForm := .kta }

-- coverage: 2.1.25 | exactReflexive | Indeclinable svayam meaning by oneself with any kta support licenses an optional tatpuruṣa.
-- reading: 2.1.25 | exactReflexive | Kāśikā reserves dvitīyā for later rules, and Nyāsa includes prefixed kta supports | Linked subantas, identity and reflexive sense of svayam, derivational suffix | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.24.htm
theorem exactReflexive : RuleExact "2.1.25" (run .freeTat reflexive) (spec .freeTat reflexiveSpec) := by
  refine ⟨correspondence _ _ _ ?_, ⟨tat selfWashed, by decide⟩,
    ⟨tat { selfWashed with lastForm := .other }, by decide⟩⟩
  intro a
  simp [reflexive, reflexiveSpec, particle, and_assoc]

def bed (a : Analysis) :=
  hasRow a.x 1 && a.x.stem == "khaṭvā" && a.lastForm == .kta &&
    decide (a.sense = .reproach)

def bedSpec (a : Analysis) : Prop :=
  triplet a.x 1 ∧ a.x.stem = "khaṭvā" ∧ a.lastForm = .kta ∧ a.sense = .reproach

private def reproach : Analysis :=
  { pair "khaṭvā" "ārūḍha" 3 0 with lastForm := .kta, sense := .reproach }

-- coverage: 2.1.26 | exactReproach | Accusative khaṭvā with a kta support yields the mandatory tatpuruṣa when the construction conveys contempt.
-- reading: 2.1.26 | exactReproach | Kāśikā retains dvitīyā and kta and excludes the phrase branch for the reproach reading | Linked nominal supports, lexical head, case, suffix and pejorative interpretation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
theorem exactReproach : RuleExact "2.1.26" (run .fixedTat bed) (spec .fixedTat bedSpec) := by
  refine ⟨correspondence _ _ _ ?_, ⟨tat reproach, by decide⟩,
    ⟨separate reproach, by decide⟩⟩
  intro a
  simp [bed, bedSpec, row_iff, and_assoc]

def partly (a : Analysis) :=
  a.lastForm == .kta && particle a "sāmi" && a.sense == .halfDone

def partlySpec (a : Analysis) : Prop :=
  .indeclinable ∈ a.left ∧ a.x.stem = "sāmi" ∧ a.sense = .halfDone ∧ a.lastForm = .kta

private def halfDone : Analysis :=
  { indecl "sāmi" "kṛta" .halfDone 0 with lastForm := .kta }

-- coverage: 2.1.27 | exactPartly | Indeclinable sāmi in the sense of half with a kta support licenses the free expression as well as tatpuruṣa.
-- reading: 2.1.27 | exactPartly | Kāśikā and Nyāsa retain kta and omit the accusative test on indeclinable sāmi | Linked supports, indeclinable and its meaning and the participial derivation | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.26.htm
theorem exactPartly : RuleExact "2.1.27" (run .freeTat partly) (spec .freeTat partlySpec) := by
  refine ⟨correspondence _ _ _ ?_, ⟨separate halfDone, by decide⟩,
    ⟨tat { halfDone with links := [] }, by decide⟩⟩
  intro a
  simp [partly, partlySpec, particle, and_comm, and_left_comm, and_assoc]

def duration (a : Analysis) := hasRow a.x 1 && a.left.contains .time

def temporal (a : Analysis) := duration a && a.lastForm == .kta

def temporalSpec (a : Analysis) : Prop :=
  triplet a.x 1 ∧ .time ∈ a.left ∧ a.lastForm = .kta

private def month : Analysis :=
  { pair "māsa" "pramita" 3 0 with left := [.time], lastForm := .kta, intervals := [true, false] }

-- coverage: 2.1.28 | exactTemporal | Accusative time-denoting first members with kta allow tatpuruṣa even without full temporal coverage.
-- reading: 2.1.28 | exactTemporal | Kāśikā with Nyāsa takes anatyantasaṃyoga as the additional use secured by retaining kta | Linked supports, actual accusative triplet, semantic time class and suffix identity | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.27.htm
theorem exactTemporal : RuleExact "2.1.28" (run .freeTat temporal) (spec .freeTat temporalSpec) := by
  refine ⟨correspondence _ _ _ ?_, ⟨tat month, by decide⟩,
    ⟨tat { month with left := [] }, by decide⟩⟩
  intro a
  simp [temporal, duration, temporalSpec, row_iff, and_assoc]

def whole (a : Analysis) := duration a && !a.intervals.isEmpty && a.intervals.all id

def wholeSpec (a : Analysis) : Prop :=
  triplet a.x 1 ∧ .time ∈ a.left ∧ true ∈ a.intervals ∧ false ∉ a.intervals

private theorem allPresent (xs : List Bool) :
    (!xs.isEmpty && xs.all id) = true ↔ true ∈ xs ∧ false ∉ xs := by
  cases xs with
  | nil => decide
  | cons x xs =>
    have h : xs.all id = true ↔ false ∉ xs := by
      rw [List.all_eq_true]
      constructor
      · intro p hf
        exact Bool.false_ne_true (p false hf)
      · intro p b hb
        cases b
        · exact False.elim (p hb)
        · rfl
    cases x <;> simp [h]

private def delight : Analysis :=
  { pair "muhūrta" "sukha" 3 0 with left := [.time], intervals := [true, true] }

-- coverage: 2.1.29 | exactThroughout | Complete temporal coverage allows an accusative time expression to compound optionally without any kta condition.
-- reading: 2.1.29 | exactThroughout | Kāśikā and Nyāsa remove kta and define atyantasaṃyoga as occupation of the entire interval | Linked supports, time denotation and a nonempty temporal partition tracking the accompanying property | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.28.htm
theorem exactThroughout : RuleExact "2.1.29" (run .freeTat whole) (spec .freeTat wholeSpec) := by
  refine ⟨correspondence _ _ _ ?_, ⟨tat delight, by decide⟩, ⟨tat month, by decide⟩⟩
  intro a
  rw [whole, Bool.and_assoc, Bool.and_eq_true, allPresent]
  simp [wholeSpec, duration, row_iff, and_assoc]

/-!
## Instrumental and ablative constructions

The guṇavacana class is supplied in the technical sense of the Nyāsa.
It covers a word characterizing the bearer through a quality, rather
than any abstract quality noun or any derivative indicating possession.
A directional causal edge from the first referent to that quality is
required. Artha is the separately mentioned lexical branch.
-/

def caused (a : Analysis) :=
  hasRow a.x 2 && (a.y.stem == "artha" ||
    (a.right.contains .quality && a.causes.contains (a.x.token, a.y.token)))

def causedSpec (a : Analysis) : Prop :=
  triplet a.x 2 ∧
    ((.quality ∈ a.right ∧ (a.x.token, a.y.token) ∈ a.causes) ∨ a.y.stem = "artha")

private def cut : Analysis :=
  { pair "śaṅkulā" "khaṇḍa" 6 0 with right := [.quality], causes := [(1,2)] }

-- coverage: 2.1.30 | exactQuality | The instrumental may compound with artha or a qualifying term whose quality it caused.
-- reading: 2.1.30 | exactQuality | Kāśikā applies tatkṛta to the guṇavacana branch, with artha separately named | Linked supports, case, technical guṇavacana category, causal dependencies and lexical identities | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.29.htm
theorem exactQuality : RuleExact "2.1.30" (run .freeTat caused) (spec .freeTat causedSpec) := by
  refine ⟨correspondence _ _ _ ?_, ⟨tat cut, by decide⟩,
    ⟨tat { cut with causes := [(2,1)] }, by decide⟩⟩
  intro a
  simp [caused, causedSpec, row_iff, or_comm]

/-- Ūnārtha covers the meaning of deficiency, e.g. vikala. We include
the supplementary avara under the same conditions as pūrva. -/
def comparison (a : Analysis) :=
  hasRow a.x 2 &&
    (["pūrva", "sadṛśa", "sama", "kalaha", "nipuṇa", "miśra", "ślakṣṇa", "avara"].contains
      a.y.stem || a.right.contains .deficiency)

def comparisonSpec (a : Analysis) : Prop :=
  triplet a.x 2 ∧ (a.y.stem = "pūrva" ∨ a.y.stem = "sadṛśa" ∨ a.y.stem = "sama" ∨
    a.y.stem = "kalaha" ∨ a.y.stem = "nipuṇa" ∨ a.y.stem = "miśra" ∨
    a.y.stem = "ślakṣṇa" ∨ a.y.stem = "avara" ∨ .deficiency ∈ a.right)

-- coverage: 2.1.31 | exactComparison | The instrumental optionally compounds with the named second members including avara and any term denoting deficiency.
-- reading: 2.1.31 | exactComparison | Kāśikā takes ūnārtha semantically and includes the avara addition | Case-bearing supports, canonical stem identities and contextual denotation of deficiency | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.30.htm
theorem exactComparison : RuleExact "2.1.31" (run .freeTat comparison) (spec .freeTat comparisonSpec) := by
  refine ⟨correspondence _ _ _ ?_, ⟨tat { pair "māṣa" "vikala" 6 0 with right := [.deficiency] },
    by decide⟩, ⟨tat (pair "māsa" "avara" 3 0), by decide⟩⟩
  intro a
  simp [comparison, comparisonSpec, row_iff, or_assoc]

/-- For the specific kṛtya grant we use the commentary's restriction
to yat and ṇyat. It gives kākapeyā, for example, but excludes a
literal obligation and the tavya formulation. Other grants under the
preceding bahulam rule are independent. -/
def hyperbole (a : Analysis) :=
  hasRow a.x 2 && a.role != .other && a.purpose != .neutral &&
    a.figurative && [Formation.yat, .nyat].contains a.lastForm

def hyperboleSpec (a : Analysis) : Prop :=
  triplet a.x 2 ∧ (a.role = .agent ∨ a.role = .instrument) ∧
    (a.purpose = .praise ∨ a.purpose = .censure) ∧ a.figurative = true ∧
      (a.lastForm = .yat ∨ a.lastForm = .nyat)

private def riverPraise : Analysis :=
  { pair "kāka" "peyā" 8 0 with
    role := .agent
    purpose := .praise
    figurative := true
    lastForm := .yat }

-- coverage: 2.1.33 | exactHyperbole | Instrumental agent or instrument with yat or ṇyat allows a tatpuruṣa when a superimposed sense expresses praise or blame.
-- reading: 2.1.33 | exactHyperbole | Kāśikā retains the two roles and restricts kṛtya to yat and ṇyat in this clause | Linked suP supports, kāraka analysis, derivational suffix and figurative and evaluative meaning | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.32.htm
theorem exactHyperbole : RuleExact "2.1.33" (run .freeTat hyperbole) (spec .freeTat hyperboleSpec) := by
  refine ⟨correspondence _ _ _ ?_, ⟨tat riverPraise, by decide⟩,
    ⟨tat { riverPraise with lastForm := .otherKrtya }, by decide⟩⟩
  intro a
  cases hr : a.role <;> cases he : a.purpose <;>
    simp [hyperbole, hyperboleSpec, row_iff, hr, he, and_assoc]

/-!
The two roles in each supplied preparation event are a conditioning
ingredient and the food it acts on. Seasoning includes pouring a
substance over a staple such as cooked rice. Mixing combines the
ingredient with a dry or firm edible such as parched grain. In both
constructions that action is implicit. Mere co-occurrence at a meal
does not supply the relation.
-/

def food (kind : Feature) (method : Process) (a : Analysis) :=
  hasRow a.x 2 && a.role == .instrument &&
    a.right.contains kind && a.process == method

def seasonSpec (a : Analysis) : Prop :=
  triplet a.x 2 ∧ a.role = .instrument ∧ .anna ∈ a.right ∧ a.process = .seasonFood

def mixSpec (a : Analysis) : Prop :=
  triplet a.x 2 ∧ a.role = .instrument ∧ .bhaksya ∈ a.right ∧ a.process = .mixIngredient

private def rice : Analysis :=
  { pair "dadhi" "odana" 6 0 with right := [.anna], role := .instrument, process := .seasonFood }

private def grain : Analysis :=
  { pair "guḍa" "dhānā" 6 2 with
    right := [.bhaksya]
    role := .instrument
    process := .mixIngredient }

-- coverage: 2.1.34 | exactSeason | An instrumental seasoning substance paired with the staple it seasons licenses optional tatpuruṣa.
-- reading: 2.1.34 | exactSeason | Kāśikā includes the implicit conditioning action relating vyañjana to anna | Nominal dependencies, case, instrument of the preparation, food category and kind of event | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.33.htm
theorem exactSeason : RuleExact "2.1.34" (run .freeTat (food .anna .seasonFood)) (spec .freeTat seasonSpec) := by
  refine ⟨correspondence _ _ _ ?_, ⟨tat rice, by decide⟩,
    ⟨tat { rice with process := .other }, by decide⟩⟩
  intro a
  simp [food, seasonSpec, row_iff, and_assoc]

-- coverage: 2.1.35 | exactMixture | An instrumental admixed substance with the bhakṣya it conditions licenses optional tatpuruṣa.
-- reading: 2.1.35 | exactMixture | Kāśikā takes bhakṣya as firm dry food and the implicit action as mixing | Linked suP supports, role of first referent, food category and preparation event | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.34.htm
theorem exactMixture : RuleExact "2.1.35" (run .freeTat (food .bhaksya .mixIngredient)) (spec .freeTat mixSpec) := by
  refine ⟨correspondence _ _ _ ?_, ⟨separate grain, by decide⟩,
    ⟨tat { grain with role := .agent }, by decide⟩⟩
  intro a
  simp [food, mixSpec, row_iff, and_assoc]

/-- This tests the four explicit fear expressions of the Kāśikā,
including its stated supplement. Other ablative compounds motivated by
the preceding bahulam (for example grāmanirgata) are outside this grant. -/
def fear (a : Analysis) :=
  ["bhaya", "bhīta", "bhīti", "bhī"].contains a.y.stem && hasRow a.x 4

def fearSpec (a : Analysis) : Prop :=
  triplet a.x 4 ∧ (a.y.stem = "bhaya" ∨ a.y.stem = "bhīta" ∨
    a.y.stem = "bhīti" ∨ a.y.stem = "bhī")

-- coverage: 2.1.37 | exactFear | Optional ablative tatpuruṣa with bhaya and the three explicitly supplied fear terms.
-- reading: 2.1.37 | exactFear | Kāśikā on bhaya with bhīta, bhīti and bhī as the named extension | Linked subantas, disambiguated ablative support and second-member lexical identity | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.36.htm
theorem exactFear : RuleExact "2.1.37" (run .freeTat fear) (spec .freeTat fearSpec) := by
  refine ⟨correspondence _ _ _ ?_, ⟨tat (pair "vṛka" "bhaya" 14 0), by decide⟩,
    ⟨tat (pair "vṛka" "bhaya" 11 0), by decide⟩⟩
  intro a
  simp [fear, fearSpec, row_iff, and_comm]
/-! ## Shared controls -/

/-- Even when two candidate rules read the same analyses and the same
semantic edge, a free branch must belong to an optional rule. -/
theorem free_iff (p : Pattern) (f : Analysis → Bool) (a : Analysis) :
    run p f ⟨a, .free a.x a.y⟩ = true ↔
      supported a ∧ f a = true ∧ (p = .freeAv ∨ p = .freeTat) := by
  rw [correspondence p f (fun x => f x = true) (fun _ => Iff.rfl)]
  simp [spec, outcome]

/-- Distinguish the two temporal grants even at the same suP slots. -/
theorem partial_time (q : Query) (gap : false ∈ q.use.intervals)
    (h : run .freeTat temporal q = true) :
    q.use.lastForm = .kta ∧ run .freeTat whole q = false := by
  refine ⟨(exactTemporal.iff_spec q |>.mp h).2.1.2.2, ?_⟩
  cases he : run .freeTat whole q with
  | false => rfl
  | true => exact False.elim ((exactThroughout.iff_spec q |>.mp he).2.1.2.2.2 gap)

example :
    run .freeAv outside (av { pair "apa" "trigarta" 0 14 with left := [.karmapravacaniya] }) = true ∧
    run .freeAv outside (av { pair "prāc" "grāma" 0 12 with firstForm := .anc }) = true ∧
    run .freeAv outside (av { pair "apa" "gata" 0 0 with left := [.indeclinable] }) = false ∧
    run .freeAv boundary (separate (indecl "ā" "pāṭaliputra" .exclusiveLimit 12)) = true ∧
    run .freeAv lineage (av { sages with right := [.birthLine] }) = true ∧
    run .freeAv collect (av { rivers with sense := .externalReferent }) = false := by decide

example :
    run .freeTat reflexive (tat { selfWashed with y := ⟨2, "dhauta", .ting 1⟩ }) = false ∧
    run .fixedTat bed (tat { reproach with sense := .other }) = false ∧
    run .freeTat caused (tat (pair "dhānya" "artha" 6 0)) = true ∧
    run .freeTat comparison (tat (pair "māsa" "avara" 6 0)) = true ∧
    run .freeTat hyperbole (tat { riverPraise with figurative := false }) = false ∧
    run .freeTat fear (tat (pair "vṛka" "bhīti" 14 0)) = true := by decide

end Panini.Certified.CompoundClass
