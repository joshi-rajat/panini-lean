import Panini.RuleExact
import Panini.Batch.B020

/-!
# Tatpuruṣa formation from a pair of subantas

Kāśikā on 2.1.1, 2.1.3–4, 2.1.11, 2.1.22 and 2.1.39–71, in the
[Puṣpā text](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/).
The numbers agree with the project's sūtrapāṭha in this range.

Each query gives two analysed subantas and an interpretation. Neither
input position is assumed to have priority. The construction IDs are
those of semantic units (sāmarthya), not of sentences or spelling
strings. The two members must belong to the same unit. Either may be
the item to which the rule assigns the subordinate role. The output
**constructs** the tatpuruṣa over the two original occurrences by
reference, in subordinate and principal order. This is the regular
order under 1.2.43 and 2.2.30 before independent ordering exceptions.
A later step determines sup retention, e.g. 6.3.2 at an ablative site.
The compound here retains both sources, including their cases.

We test one formation event, not the eventual set of well-formed
sentences. The second outcome of the 2.1.11 option leaves the two
occurrences alone at this event. It cannot arise when formation is
inapplicable. A conventional name as meaning of the *whole* requires
formation (Kāśikā on 2.1.21, 44). Neither alternative resolves other
possible analyses or further applications of different rules.

As with a lexicon or parser, an index for a lexical entry, property
or denotation refers to its analysed sense here. Identifiers in the
same field can be compared across the two members. The local rules
do not reconstruct these analyses from a spelling, decide conventional
usage under bahulam, or reconcile separate derivations. The kṣepa
and naming tests are for the submitted pair, never an unrelated use
in another part of the utterance.
-/

namespace Panini.Certified.CaseCompounds

open Batch.B020 (Case)

/-- Each item describes a lexical or semantic property in the given
interpretation. A class noun can also denote a quadruped.
The standard of comparison carries the index of the relevant quality.
Censure is indexed by the capacity in which a person is faulted. -/
inductive Sense where
  | small | near | distant | crow | site | dayPart | nightPart
  | direction | numeral
  | classNoun | quadruped | colour | like
  | praise (ground : Nat) | conventionalPraise (ground : Nat)
  | modifies (ground : Nat)
  | fault (capacity : Nat)
  | compared | standard (quality : Nat) | property (quality : Nat)
  | other (id : Nat)
  deriving DecidableEq

/-- An ordered derivational history, inner to outer, before sup.
The other kṛtyas include all entries so designated by chapter 3 other
than yat. Identifiers preserve all distinctions within a residual class. -/
inductive Affix where
  | kta | yat | cvi | otherKrtya (entry : Nat) | other (entry : Nat)
  deriving DecidableEq

inductive Gender where | masculine | feminine | neuter
  deriving DecidableEq

/-- Keys are disambiguated positive lexical entries in IAST. Gendered
variants share a key where the rule cites a prātipadika. In the nañ
contrast only, compare the positive derivational core including lexical
identifiers and affixes, treating attached nuṭ and iṭ as parts of their
hosts (Kāśikā on 60). The outer negative nañ is stored separately.
For semantic tests the descriptors and objects belong to the entire
member as used. A transferred predication has its contextual object. -/
structure Member where
  key : String
  unitId : Nat
  vibhakti : Case
  object : Nat
  ground : Nat
  senses : List Sense := []
  affixes : List Affix := []
  vyaghradiRefs : List Nat := []
  krtadiRefs : List Nat := []
  gender : Gender := .masculine
  negative : Bool := false
  time : Option Nat := none
  deriving DecidableEq

inductive Reading where
  | disparagement | debt | injunction | name | classQuestion
  | other (id : Nat)
  deriving DecidableEq

inductive Purpose where
  | ordinary | taddhita (sense : Nat) | before (outer : Member) | collective
  deriving DecidableEq

structure Transition where
  event : Nat
  subject : Nat
  initial : List Nat
  final : List Nat

structure Context where
  transitions : List Transition := []
  purpose : Purpose := .ordinary
  readings : List Reading := []
  expressedTraits : List Nat := []

inductive Slot where | left | right
  deriving DecidableEq
def Slot.flip : Slot → Slot | .left => .right | .right => .left

inductive Result where
  | tatpurusa (sub head : Slot)
  | separate
  | other
  deriving DecidableEq

structure Query where
  left : Member
  right : Member
  context : Context := {}
  result : Result

def Query.get (q : Query) : Slot → Member
  | .left => q.left
  | .right => q.right

inductive Domain where | ablative | locative | shared

/-- In the second half of the pāda the terms must predicate on a
common object on distinct grounds (Kāśikā on 49–50). Equality of case
or gender would not by itself give this. In particular the conventional
praise terms of 66 keep their own gender. -/
def frame : Domain → Member → Member → Bool
  | .ablative, x, _ => x.vibhakti == .abl
  | .locative, x, _ => x.vibhakti == .loc
  | .shared, x, y => x.object == y.object && x.ground != y.ground

def InFrame : Domain → Member → Member → Prop
  | .ablative, x, _ => x.vibhakti = .abl
  | .locative, x, _ => x.vibhakti = .loc
  | .shared, x, y => ∃ obj, x.object = obj ∧ y.object = obj ∧ x.ground ≠ y.ground

private theorem frame_iff (d : Domain) (x y : Member) :
    frame d x y = true ↔ InFrame d x y := by
  cases d <;> simp [frame,InFrame]
  rw [eq_comm (a := x.object)]
  simp

abbrev Test := Context → Member → Member → Bool
abbrev Condition := Context → Member → Member → Prop

/-- Generate actual outputs in both role assignments. -/
def produce (d : Domain) (f : Test) (q : Query) : List Result :=
  if q.left.unitId != q.right.unitId then []
  else
    let forms := [Slot.left,.right].filterMap fun slot =>
      let x := q.get slot
      let y := q.get slot.flip
      if frame d x y && f q.context x y then some (.tatpurusa slot slot.flip)
      else none
    if forms.isEmpty || q.context.readings.contains .name then forms else .separate :: forms

def run (d : Domain) (f : Test) (q : Query) : Bool := (produce d f q).contains q.result

/-- Describe an application by exhibiting the two distinct source roles
and the semantic and morphological evidence for those particular members. -/
def Licenses (d : Domain) (p : Condition) (q : Query) : Prop :=
  ∃ i j, i ≠ j ∧ (q.get i).unitId = (q.get j).unitId ∧ InFrame d (q.get i) (q.get j) ∧
    p q.context (q.get i) (q.get j) ∧
      (q.result = .tatpurusa i j ∨ (q.result = .separate ∧ .name ∉ q.context.readings))

private theorem add_option (xs : List Result) (q : Query) :
    q.result ∈ (if xs.isEmpty || q.context.readings.contains .name then xs else .separate :: xs) ↔
    ∃ z ∈ xs, q.result = z ∨ (q.result = .separate ∧ .name ∉ q.context.readings) := by
  cases xs with
  | nil => simp
  | cons a more =>
    by_cases h : Reading.name ∈ q.context.readings
    · simp [h]
    · by_cases hr : q.result = .separate <;> simp [h,hr]

private theorem run_iff {f : Test} {p : Condition} (d : Domain)
    (hf : ∀ c x y, f c x y = true ↔ p c x y) (q : Query) :
    run d f q = true ↔ Licenses d p q := by
  rw [run,List.contains_iff_mem,produce]
  by_cases h : q.left.unitId = q.right.unitId
  · rw [if_neg (by simp [h])]
    simp only [add_option,List.mem_filterMap,Bool.and_eq_true,frame_iff,hf]
    constructor
    · rintro ⟨z,⟨i,_,hs⟩,hr⟩
      have hi : i ≠ i.flip := by cases i <;> decide
      have hu : (q.get i).unitId = (q.get i.flip).unitId := by
        cases i <;> simp [Query.get,Slot.flip,h]
      split at hs
      · rename_i ht
        rw [Bool.and_eq_true,frame_iff,hf] at ht
        cases hs
        exact ⟨i,i.flip,hi,hu,ht.1,ht.2,hr⟩
      · contradiction
    · rintro ⟨i,j,hij,_,hf',hp,hr⟩
      have hj : j = i.flip := by cases i <;> cases j <;> simp_all [Slot.flip]
      subst j
      exact ⟨.tatpurusa i i.flip,⟨i,by cases i <;> simp,by simp [frame_iff,hf,hf',hp]⟩,hr⟩
  · rw [if_pos (by simp [h])]
    simp only [List.not_mem_nil,false_iff,Licenses]
    rintro ⟨i,j,hij,he,_⟩
    cases i <;> cases j <;> simp [Query.get] at hij he
    · exact h he
    · exact h he.symm

/-- Uniform check of the inherited choice, for any local test whatsoever.
In particular no independent opt-out can pass a failed semantic test. -/
theorem separate_iff (d : Domain) (f : Test) (q : Query) :
    run d f {q with result := .separate} = true ↔
      .name ∉ q.context.readings ∧
        ∃ i j, run d f {q with result := .tatpurusa i j} = true := by
  have e := run_iff (f := f) (p := fun c x y => f c x y = true) d (fun _ _ _ => Iff.rfl)
  simp only [e,Licenses,Query.get]
  constructor
  · rintro ⟨i,j,hd,hu,hf,h,hm | ⟨_,hn⟩⟩
    · contradiction
    · exact ⟨hn,i,j,i,j,hd,hu,hf,h,Or.inl rfl⟩
  · rintro ⟨hn,_,_,i,j,hd,hu,hf,h,_⟩
    exact ⟨i,j,hd,hu,hf,h,Or.inr ⟨True.intro,hn⟩⟩

/-!
## Case construction

For 39 the first three meanings include synonyms but kṛcchra is literal. The
śauṇḍādi inventory in 40 follows the Kāśikā list, including only the
locative sense of antar. We use the semantic reading of dhvāṅkṣa in
42 and the restricted yat prescription in 43. A conventional name
in 44 is a property of the whole, not of one constituent. In 45
a proper part of a day or night is required. Separate proposals under
bahulam for whole nights etc. fall outside this particular prescription.
For 46 the indeclinable tatra bears effective locative case.
-/

def lexical (x : Member) (ks : List String) :=
  !x.negative && ks.contains x.key

def Named (x : Member) (k : String) := x.key = k ∧ x.negative = false

private theorem lexical_iff (x : Member) (ks : List String) :
    lexical x ks = true ↔ ∃ k ∈ ks, Named x k := by
  simp only [lexical,Named,Bool.and_eq_true,Bool.not_eq_true',List.contains_iff_mem]
  constructor
  · rintro ⟨hn,hk⟩
    exact ⟨_,hk,rfl,hn⟩
  · rintro ⟨k,hk,he,hn⟩
    exact ⟨hn,he.symm ▸ hk⟩

def kta (y : Member) := y.affixes.getLast? == some Affix.kta
def KtaFinal (y : Member) := ∃ path, y.affixes = path ++ [.kta]
private theorem kta_iff (y : Member) : kta y = true ↔ KtaFinal y := by
  simp [kta,KtaFinal,List.getLast?_eq_some_iff]

/-- Witness builders only. The proofs quantify over both positions,
arbitrary construction and reference ids, and all case combinations. -/
private def noun (key : String) (v : Case := .nom) (s : List Sense := []) : Member :=
  {key, unitId := 5, vibhakti := v, object := 4, ground := 1, senses := s}
private def partner (key : String) (aff : List Affix := []) (s : List Sense := []) : Member :=
  {noun key with ground := 2, affixes := aff, senses := s}
private def pair (x y : Member) (rs : List Reading := []) : Query :=
  {left := x, right := y, context := {readings := rs}, result := .tatpurusa .left .right}

def fromSource : Test := fun _ x y =>
  kta y && (lexical x ["kṛcchra"] || x.senses.any [Sense.small,.near,.distant].contains)

def Source : Condition := fun _ x y =>
  KtaFinal y ∧ (Named x "kṛcchra" ∨ Sense.small ∈ x.senses ∨
    Sense.near ∈ x.senses ∨ Sense.distant ∈ x.senses)

-- coverage: 2.1.39 | exactSource | Ablative expressions of smallness, proximity or distance and literal kṛcchra compound with a kta-final member.
-- reading: 2.1.39 | exactSource | Kāśikā reads artha with the first three expressions only. The unrelated śata supplement is separate. | Two subantas, their senses, source cases, affix histories, semantic unit and proposed analysis. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
theorem exactSource : RuleExact "2.1.39" (run .ablative fromSource) (Licenses .ablative Source) := by
  let q := pair (noun "abhyāśa" .abl [.near]) (partner "āgata" [.kta])
  refine ⟨run_iff _ ?_,⟨q,by decide⟩,⟨{q with right := partner "āgata" [.kta,.other 1]},by decide⟩⟩
  intro c x y
  simp [fromSource,Source,kta_iff,lexical_iff,List.any_eq_true,and_or_left,exists_or]

def skilled : Test := fun _ _ y =>
  lexical y ["śauṇḍa","dhūrta","kitava","vyāḍa","pravīṇa","saṃvīta","antar",
    "adhi","paṭu","paṇḍita","kuśala","capala","nipuṇa"] &&
    (y.key != "antar" || y.senses.contains .site)

def SkilledHead : Condition := fun _ _ y =>
  (∃ k ∈ ["śauṇḍa","dhūrta","kitava","vyāḍa","pravīṇa","saṃvīta",
    "adhi","paṭu","paṇḍita","kuśala","capala","nipuṇa"], Named y k) ∨
    (Named y "antar" ∧ .site ∈ y.senses)

-- coverage: 2.1.40 | exactSkilled | A locative compounds with all thirteen śauṇḍādi entries, restricting antar to its site sense.
-- reading: 2.1.40 | exactSkilled | Kāśikā inventory with adhikaraṇa as the principal meaning in antar. | Linked subantas, normalized lexical entries, meanings and cases. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
theorem exactSkilled : RuleExact "2.1.40" (run .locative skilled) (Licenses .locative SkilledHead) := by
  let q := pair (noun "akṣa" .loc) (partner "śauṇḍa")
  refine ⟨run_iff _ ?_,⟨q,by decide⟩,⟨{q with right := partner "antar"},by decide⟩⟩
  intro c x y
  by_cases h : y.key = "antar"
  · simp [skilled,SkilledHead,Named,lexical,h]
  · simp [skilled,SkilledHead,lexical_iff,Named,h,or_and_right,exists_or]

def fixedLoc : Test := fun _ _ y => lexical y ["siddha","śuṣka","pakva","bandha"]

def FixedHead : Condition := fun _ _ y =>
  Named y "siddha" ∨ Named y "śuṣka" ∨ Named y "pakva" ∨ Named y "bandha"

-- coverage: 2.1.41 | exactFixed | The inherited locative construction extends to siddha, śuṣka, pakva and bandha.
-- reading: 2.1.41 | exactFixed | Kāśikā on the four lexical additions under saptamī. | Linked subantas, disambiguated lexical keys, source cases and proposed roles. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
theorem exactFixed : RuleExact "2.1.41" (run .locative fixedLoc) (Licenses .locative FixedHead) := by
  let q := pair (noun "ātapa" .loc) (partner "śuṣka")
  refine ⟨run_iff _ ?_,⟨q,by decide⟩,⟨{q with result := .tatpurusa .right .left},by decide⟩⟩
  intro c x y
  simp [fixedLoc,FixedHead,lexical_iff,or_and_right,exists_or]

def crow : Test := fun c _ y => c.readings.contains .disparagement && y.senses.contains .crow

def CrowHead : Condition := fun c _ y =>
  .crow ∈ y.senses ∧ .disparagement ∈ c.readings

-- coverage: 2.1.42 | exactCrow | A disparaging locative compound takes any crow-denoting head, including synonyms.
-- reading: 2.1.42 | exactCrow | Kāśikā semantic reading of dhvāṅkṣa, requiring kṣepa. | Source cases and unit, meaning of the head and force of the whole utterance. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
theorem exactCrow : RuleExact "2.1.42" (run .locative crow) (Licenses .locative CrowHead) := by
  let q := pair (noun "tīrtha" .loc) (partner "vāyasa" [] [.crow]) [.disparagement]
  refine ⟨run_iff _ ?_,⟨q,by decide⟩,⟨{q with context := {}},by decide⟩⟩
  intro c x y
  simp [crow,CrowHead,and_comm]

def due : Test := fun c _ y =>
  y.affixes.getLast? == some Affix.yat &&
    c.readings.any [Reading.debt,.injunction].contains

def DueHead : Condition := fun c _ y =>
  (∃ path, y.affixes = path ++ [.yat]) ∧
    (.debt ∈ c.readings ∨ .injunction ∈ c.readings)

-- coverage: 2.1.43 | exactDue | A locative combines with a yat-final requirement for a debt or injunction.
-- reading: 2.1.43 | exactDue | Kāśikā restricts kṛtya to yat and extends ṛṇa to niyoga. | Source unit, cases, outer affix identity and interpretation as debt or injunction. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
theorem exactDue : RuleExact "2.1.43" (run .locative due) (Licenses .locative DueHead) := by
  let q := pair (noun "pūrvāhṇa" .loc) (partner "geya" [.yat]) [.injunction]
  refine ⟨run_iff _ ?_,⟨q,by decide⟩,⟨{q with right := partner "gātavya" [.otherKrtya 1]},by decide⟩⟩
  intro c x y
  simp [due,DueHead,List.any_eq_true,and_or_left,exists_or,List.getLast?_eq_some_iff]

def naming : Test := fun c _ _ => c.readings.contains .name
def WholeName : Condition := fun c _ _ => .name ∈ c.readings

-- coverage: 2.1.44 | exactLocativeName | A locative and any linked subanta in a naming use must form the tatpuruṣa, with no separation output.
-- reading: 2.1.44 | exactLocativeName | Kāśikā on saṃjñā as a condition of the whole and nitya force. | Source cases, semantic unit and the intended status of the entire expression as a name. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
theorem exactLocativeName : RuleExact "2.1.44" (run .locative naming) (Licenses .locative WholeName) := by
  let q := pair (noun "vana" .loc) (partner "kiṃśuka") [.name]
  refine ⟨run_iff _ ?_,⟨q,by decide⟩,⟨{q with result := .separate},by decide⟩⟩
  intro c x y
  simp [naming,WholeName]

def timePart : Test := fun _ x y =>
  kta y && (x.senses.contains .dayPart || x.senses.contains .nightPart)
def Part : Condition := fun _ x y =>
  (.dayPart ∈ x.senses ∨ .nightPart ∈ x.senses) ∧ KtaFinal y

-- coverage: 2.1.45 | exactPart | Proper parts of either day or night in the locative compound with kta-final heads.
-- reading: 2.1.45 | exactPart | Kāśikā avayava restriction, separate bahulam usages outside this specific rule. | Linked subantas, effective source cases, period denotation and affix history. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
theorem exactPart : RuleExact "2.1.45" (run .locative timePart) (Licenses .locative Part) := by
  let q := pair (noun "pūrvarātra" .loc [.nightPart]) (partner "kṛta" [.kta])
  refine ⟨run_iff _ ?_,⟨q,by decide⟩,⟨{q with left := noun "rātri" .loc},by decide⟩⟩
  intro c x y
  simp [timePart,Part,kta_iff,and_comm]

def there : Test := fun _ x y => kta y && lexical x ["tatra"]
def Tatra : Condition := fun _ x y => Named x "tatra" ∧ KtaFinal y

-- coverage: 2.1.46 | exactThere | Locative tatra compounds with a kta-final member.
-- reading: 2.1.46 | exactThere | Kāśikā takes tatra as the particular indeclinable with effective locative value. | Semantic linkage, lexical key and effective case of the indeclinable, final affix identity. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
theorem exactThere : RuleExact "2.1.46" (run .locative there) (Licenses .locative Tatra) := by
  let q := pair (noun "tatra" .loc) (partner "pīta" [.kta])
  refine ⟨run_iff _ ?_,⟨{q with result := .separate},by decide⟩,
    ⟨{q with left := noun "atra" .loc},by decide⟩⟩
  intro c x y
  simp [there,Tatra,kta_iff,lexical_iff,and_comm]

def contempt : Test := fun c _ y => c.readings.contains .disparagement && kta y
def Disparaging : Condition := fun c _ y => KtaFinal y ∧ .disparagement ∈ c.readings

-- coverage: 2.1.47 | exactContempt | Disparagement licenses a locative plus kta compound without any time restriction.
-- reading: 2.1.47 | exactContempt | Kāśikā kṣepa as nindā, retaining saptamī and kta. | Linked subantas, effective cases, affix histories and evaluative sense. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
theorem exactContempt : RuleExact "2.1.47" (run .locative contempt) (Licenses .locative Disparaging) := by
  let q := pair (noun "udaka" .loc) (partner "viśīrṇa" [.kta]) [.disparagement]
  refine ⟨run_iff _ ?_,⟨q,by decide⟩,⟨{q with context := {}},by decide⟩⟩
  intro c x y
  simp [contempt,Disparaging,kta_iff,and_comm]

/-!
## Apposition, relative time and naming

The time indices order the events predicated of the common object.
Two indices may coincide, and either predication may lack an event.
Use the lexical entries cited by 49. In particular,
nava 'new' is distinct from the numeral. A numeral or direction word
in 50 is identified by its contextual sense. This step assigns the
tatpuruṣa structure for the name, apart from the further uses in 51.
-/

def earlier : Test := fun _ x y =>
  lexical x ["eka","sarva","jarat","purāṇa","nava","kevala"] ||
    x.time.any fun i => y.time.any fun j => decide (i < j)

def Prior : Condition := fun _ x y =>
  (∃ k ∈ ["eka","sarva","jarat","purāṇa","nava","kevala"], Named x k) ∨
  ∃ i j, x.time = some i ∧ y.time = some j ∧ i < j

-- coverage: 2.1.49 | exactPrior | Six lexical modifiers or the earlier of two events take first position at a common locus on distinct grounds.
-- reading: 2.1.49 | exactPrior | Kāśikā reads pūrvakāla relationally and the other six by lexical identity. | Subantas in a semantic unit, object and predicate grounds, lexical keys and optional event times. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
theorem exactPrior : RuleExact "2.1.49" (run .shared earlier) (Licenses .shared Prior) := by
  let q := pair {noun "snāta" with time := some 2} {partner "anulipta" with time := some 3}
  refine ⟨run_iff _ ?_,⟨q,by decide⟩,⟨{q with left := {q.left with time := some 3}},by decide⟩⟩
  intro c x y
  cases hx : x.time <;> cases hy : y.time <;> simp [earlier,Prior,hx,hy,lexical_iff]

def numberName : Test := fun c x _ =>
  c.readings.contains .name && x.senses.any [Sense.direction,.numeral].contains

def NamedGroup : Condition := fun c x _ =>
  .name ∈ c.readings ∧ (.direction ∈ x.senses ∨ .numeral ∈ x.senses)

-- coverage: 2.1.50 | exactNumberName | Direction words and numerals compound first with a co-predicated term in a name, obligatorily.
-- reading: 2.1.50 | exactNumberName | Kāśikā on saṃjñā, distinguishing this naming rule from the three uses of 51. | Construction membership, contextual reference and grounds, direction or number denotation and name of the whole. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
theorem exactNumberName : RuleExact "2.1.50" (run .shared numberName) (Licenses .shared NamedGroup) := by
  let q := pair (noun "sapta" .nom [.numeral]) (partner "ṛṣi") [.name]
  refine ⟨run_iff _ ?_,⟨q,by decide⟩,⟨{q with context := {}},by decide⟩⟩
  intro c x y
  simp [numberName,NamedGroup,List.any_eq_true,and_or_left,exists_or]

/-!
## The additional three contexts and the dvigu designation

The purpose field specifies one interpretation at this occurrence.
In particular an outer member means an actual further constituent in
the enclosing compound, not the next word in a sentence. A taddhita
context refers to the intended sense before affixation. A collective
is the intended aggregate, not a mere plurality. For the local option
under 2.1.11 see the [NIOS discussion of 2.1.51](https://cdn.nios.ac.in/cms/documents/2021/May/31/346_Sanskrit_Vyakarana_Ch3.pdf).
The subsequent provision requiring an internal compound before a
further member, discussed in the [commentaries](https://sanskritvidya.com/hi/panini/2/1/51),
is separate. Choosing the nonformation branch at this event never
asserts that a remaining larger construction will be well formed.

The source of the selected structure is independently recorded for
52. Provenance alone does not license the designation. We recheck the
entire selected formation, its role order and its numeral member.
Only the labels at issue in 2.1.23 and 2.1.52 are projected.
-/

def extended : Test := fun c x _ =>
  match c.purpose with
  | .ordinary => false
  | .collective => x.senses.contains .numeral
  | .before _ | .taddhita _ => x.senses.contains .direction || x.senses.contains .numeral

def DirectOrNumber : Condition := fun c x _ =>
  (.numeral ∈ x.senses ∧ c.purpose ≠ .ordinary) ∨
    (.direction ∈ x.senses ∧
     ((∃ sense, c.purpose = .taddhita sense) ∨ (∃ z, c.purpose = .before z)))

-- coverage: 2.1.51 | exactExtended | Numbers obtain the three additional formation contexts, directions only taddhita sense and a further member.
-- reading: 2.1.51 | exactExtended | Kāśikā scope and the 2.1.11 option at this local step, before the separate uttarapada constraint. | Linked co-predications, numeral or direction denotation, proposed taddhita meaning, outer member or aggregate reading. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
theorem exactExtended : RuleExact "2.1.51" (run .shared extended) (Licenses .shared DirectOrNumber) := by
  let q := {pair (noun "pañca" .nom [.numeral]) (partner "pūla") with
    context := {purpose := .collective}}
  refine ⟨run_iff _ ?_,⟨q,by decide⟩,
    ⟨{q with left := noun "pūrva" .nom [.direction]},by decide⟩⟩
  intro c x y
  cases h : c.purpose <;> simp [extended,DirectOrNumber,h,or_comm]

inductive SourceRule where
  | naming | extension | other (id : Nat)
  deriving DecidableEq
inductive Tag where
  | tatpurusa | dvigu | other
  deriving DecidableEq

structure Designation where
  source : SourceRule
  tree : Query
  labels : List Tag

def classify (u : Designation) : Bool :=
  match u.source, u.tree.result with
  | .extension, .tatpurusa first _ =>
    run .shared extended u.tree && (u.tree.get first).senses.contains .numeral &&
      u.labels == [.tatpurusa,.dvigu]
  | _, _ => false

def Dvigu (u : Designation) : Prop :=
  u.source = .extension ∧ u.labels = [.tatpurusa,.dvigu] ∧
    ∃ i j, u.tree.result = .tatpurusa i j ∧ i ≠ j ∧
      (u.tree.get i).unitId = (u.tree.get j).unitId ∧
      InFrame .shared (u.tree.get i) (u.tree.get j) ∧
      .numeral ∈ (u.tree.get i).senses ∧ u.tree.context.purpose ≠ .ordinary

private theorem formed_iff (q : Query) (i j : Slot) (hr : q.result = .tatpurusa i j) :
    run .shared extended q = true ↔
      i ≠ j ∧ (q.get i).unitId = (q.get j).unitId ∧
      InFrame .shared (q.get i) (q.get j) ∧
      DirectOrNumber q.context (q.get i) (q.get j) := by
  rw [exactExtended.iff_spec]
  constructor
  · rintro ⟨a,b,hd,hu,hi,hp,h | ⟨h,_⟩⟩
    · rw [hr] at h
      cases h
      exact ⟨hd,hu,hi,hp⟩
    · rw [hr] at h
      contradiction
  · rintro ⟨hd,hu,hi,hp⟩
    exact ⟨i,j,hd,hu,hi,hp,Or.inl hr⟩

-- coverage: 2.1.52 | exactDvigu | Only a numeral-first formation of 51 receives dvigu alongside tatpuruṣa, excluding the naming step alone.
-- reading: 2.1.52 | exactDvigu | Kāśikā on 52 restricts the designation to the immediately preceding three contexts. Rule 2.1.23 preserves tatpuruṣa. | Actual source of the compound, selected members and roles, contextual purpose and postulated labels. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
theorem exactDvigu : RuleExact "2.1.52" classify Dvigu := by
  let q := {pair (noun "pañca" .nom [.numeral]) (partner "kapāla") with
    context := {purpose := .taddhita 5}}
  let name := pair (noun "sapta" .nom [.numeral]) (partner "ṛṣi") [.name]
  refine ⟨?_,⟨⟨.extension,q,[.tatpurusa,.dvigu]⟩,by decide⟩,
    ⟨⟨.naming,name,[.tatpurusa,.dvigu]⟩,by decide⟩⟩
  intro u
  cases hs : u.source with
  | extension =>
    cases hr : u.tree.result with
    | tatpurusa i j =>
      simp only [classify,hs,hr,Bool.and_eq_true,formed_iff _ _ _ hr,List.contains_iff_mem,
        beq_iff_eq,Dvigu,true_and]
      constructor
      · rintro ⟨⟨⟨hd,hu,hi,hp⟩,hm⟩,hl⟩
        refine ⟨hl,i,j,rfl,hd,hu,hi,hm,?_⟩
        rcases hp with ⟨_,h⟩ | ⟨_,⟨_,h⟩ | ⟨_,h⟩⟩
        · exact h
        · simp [h]
        · simp [h]
      · rintro ⟨hl,a,b,h,hd,hu,hi,hm,hp⟩
        cases h
        exact ⟨⟨⟨hd,hu,hi,Or.inl ⟨hm,hp⟩⟩,hm⟩,hl⟩
    | _ => simp [classify,Dvigu,hs,hr]
  | _ => simp [classify,Dvigu,hs]

/-!
## Blame and comparison

A fault must concern the very ground of predication, e.g. grammatical
incompetence for a grammarian. A thief who happens to be a grammarian
does not suffice. Pāpa and aṇaka in this role take precedence under 54.
This explicitly removes the competing assignment in 53.

In comparison the two terms co-predicate by transfer. The standard in
55 is paired with a word denoting the compared subject by the very
feature shared with the standard. In 56 the comparison is implicit in
the two nouns. The list of expressed traits records any overt common
properties in the comparison, including material outside the two
members. The Kāśikā calls vyāghrādi an ākṛtigaṇa. The supplied lexical
class references cover its extensions, e.g. padma in mukha-padma.
They are independent of a particular word's role in a comparison.
-/

def ordinaryFault : Test := fun _ x y =>
  y.senses.contains (.fault x.ground) && !lexical y ["pāpa","aṇaka"]

def Fault : Condition := fun _ x y =>
  .fault x.ground ∈ y.senses ∧ ¬ Named y "pāpa" ∧ ¬ Named y "aṇaka"

def priorFault : Test := fun _ x y =>
  lexical x ["pāpa","aṇaka"] && x.senses.contains (.fault y.ground)

def PriorFault : Condition := fun _ x y =>
  .fault y.ground ∈ x.senses ∧ (Named x "pāpa" ∨ Named x "aṇaka")

-- coverage: 2.1.53 | exactFault | The criticized member comes first precisely for censure of its descriptive capacity, except pāpa and aṇaka.
-- reading: 2.1.53 | exactFault | Kāśikā śabdapravṛttinimitta restriction with the ordering exception of 54. | Common predication and distinct grounds, scope of the fault and lexical identity of the censuring term. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
theorem exactFault : RuleExact "2.1.53" (run .shared ordinaryFault) (Licenses .shared Fault) := by
  let q := pair (noun "vaiyākaraṇa") (partner "khasūci" [] [.fault 1])
  refine ⟨run_iff _ ?_,⟨q,by decide⟩,
    ⟨{q with right := partner "caura" [] [.fault 17]},by decide⟩⟩
  intro c x y
  simp [ordinaryFault,Fault,← Bool.not_eq_true,lexical_iff,or_and_right,exists_or]

-- coverage: 2.1.54 | exactPriorFault | Pāpa and aṇaka as the terms of censure take the first position, reversing the ordinary assignment.
-- reading: 2.1.54 | exactPriorFault | Kāśikā special pūrvanipāta in the corresponding censure construction. | Censured ground of predication, lexical entries, common object and semantic unit. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
theorem exactPriorFault : RuleExact "2.1.54" (run .shared priorFault) (Licenses .shared PriorFault) := by
  let q := pair (noun "nāpita") (partner "pāpa" [] [.fault 1])
  refine ⟨run_iff _ ?_,⟨{q with result := .tatpurusa .right .left},by decide⟩,⟨q,by decide⟩⟩
  intro c x y
  simp [priorFault,PriorFault,lexical_iff,or_and_right,exists_or,and_comm]

def standard : Test := fun _ x y =>
  x.senses.any fun
    | .standard n => y.senses.contains (.property n)
    | _ => false

def Standard : Condition := fun _ x y =>
  ∃ n, .standard n ∈ x.senses ∧ .property n ∈ y.senses

-- coverage: 2.1.55 | exactStandard | A comparison standard precedes the term characterizing the compared subject by the shared quality.
-- reading: 2.1.55 | exactStandard | Kāśikā upamāna with the sāmānyavacana denoting the characterized upameya. | Transferred contextual predication, semantic unit and identity of the quality for each term. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
theorem exactStandard : RuleExact "2.1.55" (run .shared standard) (Licenses .shared Standard) := by
  let q := pair (noun "śastrī" .nom [.standard 8]) (partner "śyāma" [] [.property 8])
  refine ⟨run_iff _ ?_,⟨q,by decide⟩,
    ⟨{q with right := partner "anya" [] [.property 3]},by decide⟩⟩
  intro c x y
  rw [standard,Standard,List.any_eq_true]
  constructor
  · rintro ⟨s,hs,h⟩
    cases s <;> first | contradiction | exact ⟨_,hs,List.contains_iff_mem.mp h⟩
  · rintro ⟨n,hx,hy⟩
    exact ⟨.standard n,hx,List.contains_iff_mem.mpr hy⟩

def tigerList := ["vyāghra","siṃha","ṛkṣa","ṛṣabha","candana","vṛkṣa","vṛṣa",
  "varāha","hastin","kuñjara","ruru","pṛṣata","puṇḍarīka","balāhaka"]

def silent : Test := fun c x y =>
  c.expressedTraits.isEmpty && x.senses.contains .compared &&
    (lexical y tigerList || y.vyaghradiRefs != []) &&
    y.senses.any fun
      | .standard _ => true
      | _ => false

def Silent : Condition := fun c x y =>
  (∀ n, n ∉ c.expressedTraits) ∧ .compared ∈ x.senses ∧
    ((∃ k ∈ tigerList, Named y k) ∨ ∃ i, i ∈ y.vyaghradiRefs) ∧
    ∃ n, .standard n ∈ y.senses

-- coverage: 2.1.56 | exactSilent | The compared subject precedes a vyāghrādi standard exactly when the common property is unexpressed.
-- reading: 2.1.56 | exactSilent | Kāśikā open vyāghrādi gaṇa and sāmānyāprayoga, including the reversed role assignment relative to 55. | Common predication, roles in comparison, lexical references for the open gaṇa and overt traits in the construction. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
theorem exactSilent : RuleExact "2.1.56" (run .shared silent) (Licenses .shared Silent) := by
  let q := pair (noun "puruṣa" .nom [.compared]) (partner "vyāghra" [] [.standard 12])
  refine ⟨run_iff _ ?_,⟨q,by decide⟩,
    ⟨{q with context := {expressedTraits := [12]}},by decide⟩⟩
  intro c x y
  have hs : (y.senses.any fun
      | .standard _ => true
      | _ => false) = true ↔ ∃ n, .standard n ∈ y.senses := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨s,hs,h⟩
      cases s <;> first | contradiction | exact ⟨_,hs⟩
    · rintro ⟨n,h⟩
      exact ⟨.standard n,h,rfl⟩
  have he : c.expressedTraits.isEmpty = true ↔ ∀ n, n ∉ c.expressedTraits := by
    cases c.expressedTraits <;> simp
    rename_i n _
    exact ⟨n,fun hn => False.elim (hn rfl)⟩
  have hg : (y.vyaghradiRefs != []) = true ↔ ∃ i, i ∈ y.vyaghradiRefs := by
    cases y.vyaghradiRefs <;> simp
  simp only [silent,Silent,Bool.and_eq_true,Bool.or_eq_true,hs,he,hg,
    lexical_iff,List.contains_iff_mem,and_assoc]

/-!
## The two gaṇas of 59

The Kāśikā lists the members of śreṇyādi and treats kṛtādi as open.
We include the recited fourteen heads, with an independent lexical
reference for additional kṛtādi items. The [Nyāsa](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.58.htm)
distinguishes bringing a status about from modifying an entity that
already has it. A semantic change of status is tested against the two
successive sets of predicates at this event. An actual cvi-final
member follows the different gati route under 2.2.18.
-/

def sreniList :=
  ["śreṇi","eka","pūga","kuṇḍa","rāśi","viśikha","nicaya","nidhāna","indra","deva",
    "muṇḍa","bhūta","śravaṇa","vadānya","adhyāpaka","abhirūpaka","brāhmaṇa","kṣatriya",
    "paṭu","paṇḍita","kuśala","capala","nipuṇa","kṛpaṇa"]

def krtaList := ["kṛta","mita","mata","bhūta","ukta","samājñāta","samāmnāta","samākhyāta",
    "saṃbhāvita","avadhārita","nirākṛta","avakalpita","upakṛta","upākṛta"]

def newState : Test := fun c x y =>
  lexical x sreniList && (lexical y krtaList || !y.krtadiRefs.isEmpty) &&
    x.affixes.getLast? != some Affix.cvi &&
    c.transitions.any fun t => t.event == y.ground && t.subject == x.object &&
      !t.initial.contains x.ground && t.final.contains x.ground

def NewState : Condition := fun c x y =>
  (∃ k ∈ sreniList, Named x k) ∧
    ((∃ k ∈ krtaList, Named y k) ∨ ∃ id, id ∈ y.krtadiRefs) ∧
    ¬ (∃ stem, x.affixes = stem ++ [.cvi]) ∧
    ∃ t ∈ c.transitions, t.event = y.ground ∧ t.subject = x.object ∧
      x.ground ∉ t.initial ∧ x.ground ∈ t.final

-- coverage: 2.1.59 | exactNewState | Śreṇyādi combines with kṛtādi for a newly acquired status without overt final cvi.
-- reading: 2.1.59 | exactNewState | Kāśikā with the Nyāsa abhūtatadbhāva interpretation and the separate cvi route of 2.2.18. | Subantas and co-predication, lexical extensions of the open head gaṇa, derivational affixes and initial and final states. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
theorem exactNewState : RuleExact "2.1.59" (run .shared newState) (Licenses .shared NewState) := by
  let q := {pair (noun "śreṇi") (partner "kṛta" [.kta]) with
    context := {transitions := [⟨2,4,[3],[1,3]⟩]}}
  refine ⟨run_iff _ ?_,⟨q,by decide⟩,
    ⟨{q with context := {transitions := [⟨2,4,[1,3],[1,3]⟩]}},by decide⟩⟩
  intro c x y
  have hr : (!y.krtadiRefs.isEmpty) = true ↔ ∃ id, id ∈ y.krtadiRefs := by
    cases y.krtadiRefs <;> simp
  simp only [newState,NewState,Bool.and_eq_true,Bool.or_eq_true,lexical_iff,hr,
    bne_iff_ne,ne_eq,List.getLast?_eq_some_iff,List.any_eq_true,beq_iff_eq,
    Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem,and_assoc]

/-!
## Positive and negative kta, praise and questions

The contrast test compares the complete normalized derivational data,
not just the final syllables of the two words. Keys distinguish prefixed stems and homonyms. The core and entire
suffix history are compared before inflection and apart from polarity.
Contrasts under the separate kṛtāpakṛta supplement are not licensed
by this nañ prescription alone.

Each praise descriptor points to the ground being commended. Praise
directed at a bystander cannot qualify this pair. For 62 the praise
of the subject is independent of whether a quality is separately
expressed (Nyāsa, [Vṛndāraka](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.61.htm)).
-/

def contrast : Test := fun _ x y =>
  !x.negative && y.negative && kta x && (x.key,x.affixes) == (y.key,y.affixes)

def Contrast : Condition := fun _ x y =>
  x.negative = false ∧ y.negative = true ∧ x.key = y.key ∧
    ∃ path, x.affixes = path ++ [.kta] ∧ y.affixes = path ++ [.kta]

-- coverage: 2.1.60 | exactPolarity | The unnegated kta member precedes its nañ counterpart with an otherwise identical derivation.
-- reading: 2.1.60 | exactPolarity | Kāśikā takes nañ as the sole difference and treats nuṭ and iṭ as belonging to their hosts. | Common object, distinct grounds, normalized lexical identity, complete affix histories and outer nañ analysis. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
theorem exactPolarity : RuleExact "2.1.60" (run .shared contrast) (Licenses .shared Contrast) := by
  let q := pair {noun "kṛ" with affixes := [.kta]}
    {partner "kṛ" [.kta] with negative := true}
  refine ⟨run_iff _ ?_,⟨q,by decide⟩,⟨{q with right := {q.right with key := "bhuj"}},by decide⟩⟩
  intro c x y
  simp only [contrast,Contrast,Bool.and_eq_true,Bool.not_eq_true',kta_iff,KtaFinal,
    beq_iff_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨hx,hy⟩,⟨path,hp⟩⟩,hk,he⟩
    exact ⟨hx,hy,hk,path,hp,he.symm.trans hp⟩
  · rintro ⟨hx,hy,hk,path,hp,hq⟩
    exact ⟨⟨⟨hx,hy⟩,⟨path,hp⟩⟩,hk,hp.trans hq.symm⟩

def honours (x y : Member) :=
  x.senses.contains (.praise y.ground) || x.senses.contains (.conventionalPraise y.ground)

def Praises (x y : Member) :=
  .praise y.ground ∈ x.senses ∨ .conventionalPraise y.ground ∈ x.senses

private theorem honours_iff (x y : Member) : honours x y = true ↔ Praises x y := by
  simp [honours,Praises]

/-!
The [Nyāsa on 2.1.68](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.67.htm)
discusses tulya-mahān explicitly. Praise could suggest putting mahat
first. Where 68 orders the same members in reverse, the later rule
prevails. We test the actual 68 conditions, including both kṛtya and
tulya routes and the non-class requirement. This only suppresses the
conflicting assignment. The praise prescription still licenses
mahā-puruṣa.
-/

def isKrtya : Affix → Bool
  | .yat | .otherKrtya _ => true
  | _ => false

def nonClass : Test := fun _ x y =>
  !y.senses.contains .classNoun &&
    (x.affixes.getLast?.any isKrtya || x.senses.contains .like)

def NonClass : Condition := fun _ x y =>
  .classNoun ∉ y.senses ∧
    ((∃ pre, x.affixes = pre ++ [.yat]) ∨
     (∃ pre id, x.affixes = pre ++ [.otherKrtya id]) ∨ .like ∈ x.senses)

private theorem nonClass_iff (c : Context) (x y : Member) :
    nonClass c x y = true ↔ NonClass c x y := by
  have hk : x.affixes.getLast?.any isKrtya = true ↔
      x.affixes.getLast? = some .yat ∨ ∃ id, x.affixes.getLast? = some (.otherKrtya id) := by
    cases x.affixes.getLast? with
    | none => simp
    | some a => cases a <;> simp [isKrtya]
  simp only [nonClass,NonClass,Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_true,
    ← Bool.not_eq_true,List.contains_iff_mem,hk,List.getLast?_eq_some_iff,or_assoc]
  rw [show (∃ id pre, x.affixes = pre ++ [.otherKrtya id]) ↔
    (∃ pre id, x.affixes = pre ++ [.otherKrtya id]) from exists_comm]

def praiseFirst : Test := fun c x y =>
  honours x y && lexical x ["sat","mahat","parama","uttama","utkṛṣṭa"] &&
    !nonClass c y x

def PraiseFirst : Condition := fun c x y =>
  (Named x "sat" ∨ Named x "mahat" ∨ Named x "parama" ∨ Named x "uttama" ∨
    Named x "utkṛṣṭa") ∧ Praises x y ∧ ¬ NonClass c y x

-- coverage: 2.1.61 | exactPraiseFirst | Sat, mahat, parama, uttama and utkṛṣṭa precede the term they commend except where 2.1.68 mandates the opposite order.
-- reading: 2.1.61 | exactPraiseFirst | Kāśikā pūjā reading with priority of 2.1.68 as in the Nyāsa on tulya-mahān. | Co-predication, entries, direction of praise, class readings, tulya synonyms and suffix histories. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.67.htm
theorem exactPraiseFirst : RuleExact "2.1.61" (run .shared praiseFirst) (Licenses .shared PraiseFirst) := by
  let q := pair (noun "mahat" .nom [.praise 2]) (partner "puruṣa")
  refine ⟨run_iff _ ?_,⟨q,by decide⟩,
    ⟨pair (noun "utkṛṣṭa") (partner "go"),by decide⟩⟩
  intro c x y
  simp [praiseFirst,PraiseFirst,honours_iff,lexical_iff,or_and_right,exists_or,
    ← Bool.not_eq_true,nonClass_iff,and_or_left,and_assoc,and_left_comm,and_comm]

def praiseLast : Test := fun _ x y =>
  lexical y ["vṛndāraka","nāga","kuñjara"] && honours y x

def PraiseLast : Condition := fun _ x y =>
  Praises y x ∧ (Named y "vṛndāraka" ∨ Named y "nāga" ∨ Named y "kuñjara")

-- coverage: 2.1.62 | exactPraiseLast | The praised subject precedes vṛndāraka, nāga or kuñjara in commendatory use.
-- reading: 2.1.62 | exactPraiseLast | Kāśikā pūjā reading. A separately expressed quality does not cancel this prescription. | Co-predication, entries and direction of praise, with no restriction to jāti. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
theorem exactPraiseLast : RuleExact "2.1.62" (run .shared praiseLast) (Licenses .shared PraiseLast) := by
  let q := pair (noun "aśva") (partner "nāga" [] [.praise 1])
  refine ⟨run_iff _ ?_,⟨q,by decide⟩,⟨{q with right := partner "nāga"},by decide⟩⟩
  intro c x y
  simp [praiseLast,PraiseLast,honours_iff,lexical_iff,or_and_right,exists_or,and_comm]

def asking : Test := fun c x _ =>
  lexical x ["katara","katama"] && c.readings.contains .classQuestion

def Asking : Condition := fun c x _ =>
  .classQuestion ∈ c.readings ∧ (Named x "katara" ∨ Named x "katama")

-- coverage: 2.1.63 | exactAsking | Katara or katama takes first position in a question about class membership.
-- reading: 2.1.63 | exactAsking | Kāśikā jātiparipraśna, excluding questions that identify an individual alone. | Co-predication, interrogative lexical identity and subject matter of the question. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
theorem exactAsking : RuleExact "2.1.63" (run .shared asking) (Licenses .shared Asking) := by
  let q := pair (noun "katara") (partner "kaṭha") [.classQuestion]
  refine ⟨run_iff _ ?_,⟨q,by decide⟩,
    ⟨pair (noun "katama") (partner "devadatta"),by decide⟩⟩
  intro c x y
  simp [asking,Asking,lexical_iff,or_and_right,exists_or,and_comm]

def scorn : Test := fun c x _ => lexical x ["kim"] && c.readings.contains .disparagement

def Scorn : Condition := fun c x _ => .disparagement ∈ c.readings ∧ Named x "kim"

-- coverage: 2.1.64 | exactScorn | Kim takes the first role with a co-predicated term in disparagement, excluding ordinary inquiry.
-- reading: 2.1.64 | exactScorn | Kāśikā on kiṃ kṣepe, before any independent samāsānta decision. | Two subantas, common object on separate grounds, kim identity and force of the utterance. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
theorem exactScorn : RuleExact "2.1.64" (run .shared scorn) (Licenses .shared Scorn) := by
  let q := pair (noun "kim") (partner "rājan") [.disparagement]
  refine ⟨run_iff _ ?_,⟨q,by decide⟩,⟨{q with context := {}},by decide⟩⟩
  intro c x y
  simp [scorn,Scorn,lexical_iff,and_comm]

/-!
## Class expressions and gender-sensitive ordering

In 65 the feminine form yuvati uses the yuvan key with feminine gender.
The pre-pausal key vehat stands for the stem seen in vehad-baṣkayaṇī.
The entries poṭā, gṛṣṭi, dhenu, vaśā, vehat and baṣkayaṇī are the
particular lexical readings explained in the Kāśikā. We follow the
plain list prescription here. Inclusion of dhūrta licenses it even
outside censure, where 53 alone cannot help.

In 66 conventional praise is a lexical sense, as in matallikā and
prakāṇḍa. A transient complimentary use alone does not suffice.
A fixed-gender term retains its own gender. By contrast, the adjectival
pairs in 67 agree, with yuvati and jaratī represented as the feminine
forms of their corresponding entries. The Nyāsa documents both
jaratī and jarat readings under
[yuva](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.66.htm).
-/

def classPartner : Test := fun _ x y =>
  x.senses.contains .classNoun &&
    (lexical y ["poṭā","stoka","katipaya","gṛṣṭi","dhenu","vaśā","vehat",
      "baṣkayaṇī","pravaktṛ","śrotriya","adhyāpaka","dhūrta"] ||
     (lexical y ["yuvan"] && y.gender == .feminine))

def ClassPartner : Condition := fun _ x y =>
  .classNoun ∈ x.senses ∧
    (Named y "poṭā" ∨ (Named y "yuvan" ∧ y.gender = .feminine) ∨ Named y "stoka" ∨
     Named y "katipaya" ∨ Named y "gṛṣṭi" ∨ Named y "dhenu" ∨ Named y "vaśā" ∨
     Named y "vehat" ∨ Named y "baṣkayaṇī" ∨ Named y "pravaktṛ" ∨ Named y "śrotriya" ∨
     Named y "adhyāpaka" ∨ Named y "dhūrta")

-- coverage: 2.1.65 | exactClassPartner | A class-denoting subanta comes before the thirteen poṭā and related entries including feminine yuvati and non-censuring dhūrta.
-- reading: 2.1.65 | exactClassPartner | Kāśikā list with dhūrta included without requiring censure. | Co-predication, lexical readings, gender of the yuvan derivative and class denotation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
theorem exactClassPartner : RuleExact "2.1.65" (run .shared classPartner) (Licenses .shared ClassPartner) := by
  let q := pair (noun "kaṭha" .nom [.classNoun]) (partner "dhūrta")
  refine ⟨run_iff _ ?_,⟨q,by decide⟩,⟨pair (noun "devadatta") (partner "pravaktṛ"),by decide⟩⟩
  intro c x y
  simp [classPartner,ClassPartner,lexical_iff,or_and_right,exists_or,or_assoc,or_left_comm,or_comm]

def classPraise : Test := fun _ x y =>
  y.senses.contains (.conventionalPraise x.ground) && x.senses.contains .classNoun

def ClassPraise : Condition := fun _ x y =>
  .classNoun ∈ x.senses ∧ .conventionalPraise x.ground ∈ y.senses

-- coverage: 2.1.66 | exactClassPraise | A class expression precedes its conventional commendatory term even when the lexical genders differ.
-- reading: 2.1.66 | exactClassPraise | Kāśikā restricts praśaṃsā to established lexical praise, retaining the genders of fixed-gender terms. | Lexically established evaluative usage, target of praise, class denotation and common predication. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
theorem exactClassPraise : RuleExact "2.1.66" (run .shared classPraise) (Licenses .shared ClassPraise) := by
  let q := pair (noun "aśva" .nom [.classNoun])
    {partner "prakāṇḍa" [] [.conventionalPraise 1] with gender := .neuter}
  refine ⟨run_iff _ ?_,⟨q,by decide⟩,
    ⟨{q with right := partner "anya" [] [.praise 1]},by decide⟩⟩
  intro c x y
  simp [classPraise,ClassPraise,and_comm]

def youthful : Test := fun _ x y =>
  lexical x ["yuvan"] && x.gender == y.gender &&
    lexical y ["khalati","palita","valina","jarat"]

def Youthful : Condition := fun _ x y =>
  Named x "yuvan" ∧ x.gender = y.gender ∧
    (Named y "khalati" ∨ Named y "palita" ∨ Named y "valina" ∨ Named y "jarat")

-- coverage: 2.1.67 | exactYouthful | Yuvan precedes each of the four age predicates with agreement, including yuvati and jaratī.
-- reading: 2.1.67 | exactYouthful | Kāśikā inclusion of gendered variants, reinforced by the Nyāsa on both readings of jarat. | Lexical entries before gender differentiation, actual gender and shared reference on distinct grounds. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
theorem exactYouthful : RuleExact "2.1.67" (run .shared youthful) (Licenses .shared Youthful) := by
  let q := pair {noun "yuvan" with gender := .feminine} {partner "jarat" with gender := .feminine}
  refine ⟨run_iff _ ?_,⟨q,by decide⟩,
    ⟨{q with right := partner "jarat"},by decide⟩⟩
  intro c x y
  simp [youthful,Youthful,lexical_iff,or_and_right,exists_or,and_assoc]

/-!
For 68 the like sense means an actual synonym of tulya, as distinguished
by the Nyāsa from a metaphor merely implying likeness. For 69 a colour
sense means a particular colour, including variegated colouring. The
qualifier relates to the qualified colour in the contextual whole,
including transfer from a part. We retain the adjective relation
explicitly as in the Nyāsa on
[varṇa](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.68.htm).
-/

-- coverage: 2.1.68 | exactNonClass | Kṛtya-final expressions and lexical synonyms of tulya precede a non-class term.
-- reading: 2.1.68 | exactNonClass | Kāśikā two routes with the strict jāti exclusion and Nyāsa on tulya synonyms. | Shared predication, classified suffix history, lexical meaning and class status of the other term. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
theorem exactNonClass : RuleExact "2.1.68" (run .shared nonClass) (Licenses .shared NonClass) := by
  let q := pair {noun "bhuj" with affixes := [.otherKrtya 2]} (partner "uṣṇa")
  refine ⟨run_iff _ ?_,⟨q,by decide⟩,
    ⟨{q with right := partner "odana" [] [.classNoun]},by decide⟩⟩
  exact nonClass_iff

def colours : Test := fun _ x y =>
  x.senses.contains .colour && x.senses.contains (.modifies y.ground) && y.senses.contains .colour

def Colours : Condition := fun _ x y =>
  (∀ z ∈ [x,y], .colour ∈ z.senses) ∧ .modifies y.ground ∈ x.senses

-- coverage: 2.1.69 | exactColours | Two particular colour expressions in the qualifier and qualified relation compound in that order.
-- reading: 2.1.69 | exactColours | Kāśikā with predication via a part and Nyāsa inheritance of the modifier relation. | Colour readings, semantic modification relation, common contextual object and separate grounds. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
theorem exactColours : RuleExact "2.1.69" (run .shared colours) (Licenses .shared Colours) := by
  let q := pair (noun "kṛṣṇa" .nom [.colour,.modifies 2]) (partner "śabala" [] [.colour])
  refine ⟨run_iff _ ?_,⟨q,by decide⟩,⟨{q with result := .tatpurusa .right .left},by decide⟩⟩
  intro c x y
  simp [colours,Colours,and_assoc,and_comm,and_left_comm]

/-!
The Kāśikā on 70 partitions śramaṇādi by gender of citation. The seven
feminine entries combine with kumārī only, the other eight also with
kumāra. In 71 we include the Kāśikā's explicit jāti restriction, so a
proper name of an individual cow does not count.
-/

def feminineOnlyHeads := ["śramaṇā","pravrajitā","kulaṭā","garbhiṇī","tāpasī","dāsī","bandhakī"]
def bothGenderHeads := ["adhyāpaka","abhirūpaka","paṇḍita","paṭu","mṛdu","kuśala","capala","nipuṇa"]

def junior : Test := fun _ x y =>
  lexical x ["kumāra"] && x.gender == y.gender &&
    match y.gender with
    | .feminine => lexical y (feminineOnlyHeads ++ bothGenderHeads)
    | .masculine => lexical y bothGenderHeads
    | .neuter => false

def Junior : Condition := fun _ x y =>
  Named x "kumāra" ∧ x.gender = y.gender ∧
    (((∃ k ∈ feminineOnlyHeads, Named y k) ∧ x.gender = .feminine) ∨
      ((∃ k ∈ bothGenderHeads, Named y k) ∧ (x.gender = .masculine ∨ x.gender = .feminine)))

-- coverage: 2.1.70 | exactJunior | Kumāra or kumārī precedes the fifteen śramaṇādi members with the two distinct gender restrictions.
-- reading: 2.1.70 | exactJunior | Kāśikā split of seven female-only entries and eight with both genders. | Identified gendered derivatives of the cited entries, two genders in the actual use and common predication. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
theorem exactJunior : RuleExact "2.1.70" (run .shared junior) (Licenses .shared Junior) := by
  let q := pair {noun "kumāra" with gender := .feminine}
    {partner "śramaṇā" with gender := .feminine}
  refine ⟨run_iff _ ?_,⟨q,by decide⟩,⟨{q with left := noun "kumāra"},by decide⟩⟩
  intro c x y
  cases hx : x.gender <;> cases hy : y.gender <;>
    simp [junior,Junior,hx,hy,lexical_iff,or_and_right,exists_or]

def pregnant : Test := fun _ x y =>
  lexical y ["garbhiṇī"] && y.gender == .feminine &&
    [Sense.quadruped,.classNoun].all x.senses.contains

def Pregnant : Condition := fun _ x y =>
  .quadruped ∈ x.senses ∧ .classNoun ∈ x.senses ∧
    Named y "garbhiṇī" ∧ y.gender = .feminine

-- coverage: 2.1.71 | exactPregnant | A quadruped class term takes first position with garbhiṇī, excluding individual names and nonquadruped classes.
-- reading: 2.1.71 | exactPregnant | Kāśikā with the stated catuṣpāj-jāti restriction. | Common predication, animal and class readings, identity of the feminine garbhiṇī entry. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
theorem exactPregnant : RuleExact "2.1.71" (run .shared pregnant) (Licenses .shared Pregnant) := by
  let q := pair {noun "go" .nom [.classNoun,.quadruped] with gender := .feminine}
    {partner "garbhiṇī" with gender := .feminine}
  refine ⟨run_iff _ ?_,⟨q,by decide⟩,
    ⟨{q with left := {noun "kālākṣī" .nom [.quadruped] with gender := .feminine}},by decide⟩⟩
  intro c x y
  simp [pregnant,Pregnant,lexical_iff,and_assoc,and_comm,and_left_comm]




/-- A numeral in a name alone qualifies for 50. No route through 51
or 52 is obtained merely by relabelling the source. -/
example :
    let q := pair (noun "sapta" .nom [.numeral]) (partner "ṛṣi") [.name]
    run .shared numberName q = true ∧ run .shared extended q = false ∧
      classify ⟨.extension,q,[.tatpurusa,.dvigu]⟩ = false := by decide

/-- The same change of status, with and without the overt cvi affix. -/
example :
    let q := {pair (noun "śreṇi") (partner "kṛta" [.kta]) with
      context := {transitions := [⟨2,4,[],[1]⟩]}}
    run .shared newState q = true ∧
      run .shared newState {q with left := {q.left with affixes := [.cvi]}} = false := by decide


/-- No first-role assignment survives against a reversed application
of the later kṛtya or tulya prescription on these very members. -/
theorem later_priority (q : Query) (i j : Slot) :
    run .shared nonClass {q with result := .tatpurusa j i} = true →
      run .shared praiseFirst {q with result := .tatpurusa i j} = false := by
  rw [exactNonClass.iff_spec,← Bool.not_eq_true,exactPraiseFirst.iff_spec]
  rintro ⟨a,b,_,_,_,h,h₁⟩ ⟨u,v,_,_,_,⟨_,_,hn⟩,h₂⟩
  simp at h₁ h₂
  rcases h₁ with ⟨rfl,rfl⟩
  rcases h₂ with ⟨rfl,rfl⟩
  exact hn h

example :
    let q := pair (noun "mahat" .nom [.praise 2]) (partner "tulya" [] [.like])
    run .shared nonClass {q with result := .tatpurusa .right .left} = true ∧
      run .shared praiseFirst q = false := by decide


end Panini.Certified.CaseCompounds
