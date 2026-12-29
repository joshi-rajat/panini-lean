import Panini.Derivation.Tatpurusha
import Panini.Batch.B118
import Panini.Batch.B119
import Panini.Batch.B120
import Panini.Batch.B121
import Panini.Batch.B122

/-!
# Which compound actually receives a final suffix?

Two analyses of a linked pair are compared. In a genitive tatpuruṣa
the dependent and governor determine the order. In a possessive
bahuvrīhi the members are supplied in their internal order and describe
a distinct possessor. Assume appropriate co-predication or an accepted
particle construction, e.g. the nañ analysis under 2.2.24. The graph
records connection and the indices distinguish the terms and target.
Only the compound alternative is collected, omitting a separate phrase.

The lexical restrictions are different for the two readings. The internal
genitive examples concern ordinary possession, especially the mṛga reading
of 5.4.98. They exclude praise, contempt, negation, comparison, directional
and derivative constructions. The external examples are non-Vedic.
We assume no other independently licensed ending. We follow the sakthi
reading in 5.4.121 and use its two alternatives after nañ, dus and su.
Declining that ac does not reopen either ṣac or residual kap. Compare
the explicit observation on hali in the Bālamanoramā there.

Outputs retain the technical suffix. We compute the local right stem
for a-suffixes and leave ka segmented. No first-member sandhi, inflection,
accent or later shortening. In particular a medial rājan remains a lexical
key. Empty output signifies failure or a case outside this fragment.

Kāśikā, Nyāsa and Bālamanoramā at the following rules
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.24.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.31.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.76.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.91.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/5/5.4.98.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.113.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.121.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.151.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.153.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.154.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.155.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.156.htm
-/

namespace Panini.Derivation.Samasanta

open Batch

abbrev Input := Tatpurusha.Input

inductive Reading where
  | internalGenitive
  | externalOwner (owner : Nat)
  deriving DecidableEq, Repr

def classify (q : Input) : Reading → List B023.Pair
  | .internalGenitive => Tatpurusha.compounds q .possessor
  | .externalOwner t =>
    let req := B023.Request.description [q.dependentId, q.governorId] t .gen
    if Tatpurusha.linked q && B023.analyze req == some (.bahuvrihi, .optional)
    then [(q.dep, q.head)] else []

def viable (q : Input) : Reading → Prop
  | .internalGenitive => True
  | .externalOwner t => t ≠ q.dependentId ∧ t ≠ q.governorId

def ordered (q : Input) : Reading → B023.Pair
  | .internalGenitive => Tatpurusha.ordered q
  | .externalOwner _ => (q.dep, q.head)

-- coverage: 2.2.8 | classify_iff | The connected possessive genitive route yields precisely the ordered compound pair.
-- coverage: 2.2.24 | classify_iff | An external possessor must be distinct from both members on the linked binary description route.
-- connects: Panini.Derivation.Tatpurusha | Panini.Batch.B023 | classify_iff | The same connected members support different ordered analyses depending on the bearer of the description.
theorem classify_iff (q : Input) (r : Reading) (p : B023.Pair) :
    p ∈ classify q r ↔ Tatpurusha.linked q = true ∧ viable q r ∧ p = ordered q r := by
  cases r with
  | internalGenitive => exact Tatpurusha.compound_iff q .possessor p
  | externalOwner t =>
    by_cases h : Tatpurusha.linked q = true <;>
      simp [classify, h, B023.analyze, B023.license, B023.separatelyNamed, viable, ordered]

inductive Affix where
  | ac | tac | zac | kap
  deriving DecidableEq, Repr

structure Final where
  stem : String
  suffix : Option Affix
  deriving DecidableEq, Repr

def Final.pieces (f : Final) : List String :=
  if f.suffix = some .kap then [f.stem, "ka"] else [f.stem]

def from119 : B119.Affix → Affix
  | .ac => .ac
  | .tac => .tac

def internalLast : String → Option B119.Head
  | "rājan" => some .rajan
  | "rājñī" => some .rajni
  | "sakhi" => some .sakhi
  | "sakthi" => some .sakthi
  | _ => none

/-- A bare danta is in scope because of the reversal in 2.2.31. -/
def internal (p : B023.Pair) : List Final :=
  if p.2 = "danta" then [⟨p.2, none⟩] else
  match internalLast p.2 with
  | none => []
  | some h =>
    match B119.derive { first := p.1, history := .supLuk } h with
    | none => [⟨p.2, none⟩]
    | some (a, s) => [⟨s, some (from119 a)⟩]

-- coverage: 5.4.91 | internal_series | The actual last member distinguishes rājan and sakhi with ṭac from bare rājñī after sup removal.
theorem internal_series (l : String) :
    internal (l, "rājan") = [⟨"rāja", some .tac⟩] ∧
    internal (l, "sakhi") = [⟨"sakha", some .tac⟩] ∧
    internal (l, "rājñī") = [⟨"rājñī", none⟩] := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## Specific prescriptions in the external reading -/

inductive Member where
  | aksi | sakthi | hali | uras | nau | yasas | sreyas | sreyasi | kumari
  deriving DecidableEq, Repr

def Member.stem : Member → String
  | .aksi => "akṣi" | .sakthi => "sakthi" | .hali => "hali"
  | .uras => "uras" | .nau => "nau" | .yasas => "yaśas"
  | .sreyas => "śreyas" | .sreyasi => "śreyasī" | .kumari => "kumārī"

def member? : String → Option Member
  | "akṣi" => some .aksi | "sakthi" => some .sakthi | "hali" => some .hali
  | "uras" => some .uras | "nau" => some .nau | "yaśas" => some .yasas
  | "śreyas" => some .sreyas | "śreyasī" => some .sreyasi | "kumārī" => some .kumari
  | _ => none

theorem member_roundtrip (m : Member) : member? m.stem = some m := by
  cases m <;> decide

structure Profile where
  anatomical : Bool := false
  name : Bool := false
  deriving DecidableEq, Repr

/-- On both i-stems apply the same local vowel replacement while retaining
the affix identity returned by the distinct decisions. B120 uses SLP1
for the right member. Its two branches here never test the left string. -/
def early (l : String) (m : Member) (b : Bool) : Option (List Final) :=
  match m with
  | .aksi | .sakthi =>
    let head := if m = .aksi then "akzi" else "sakTi"
    let a := B120.bahu l head (if b then .anatomy else .other)
    let c : B118.Compound :=
      { first := l, last := m.stem, kind := .bahuvrihi,
        reading := if b then .bodilyEye else .ordinary }
    let changed := B121.changeEnd m.stem "a"
    if a = .required head .zac then some [⟨changed, some .zac⟩]
    else if B118.regular? c = some .ac then some [⟨changed, some .ac⟩] else none
  | _ => none

def acOption (l : String) (y : B121.Last) : Option (List Final) :=
  match B121.binary l y {} with
  | .either .keep .ac =>
    some [⟨B121.Edit.apply y.stem .keep, none⟩, ⟨B121.Edit.apply y.stem .ac, some .ac⟩]
  | _ => none

def later (l : String) : Member → Option (List Final)
  | .sakthi => acOption l .sakthi
  | .hali => acOption l .hali
  | _ => none

/-- Selection is at the level of a whole prescription. A specific rule
that includes an unchanged branch has already occupied this position. -/
def specific (l : String) (m : Member) (b : Bool) : Option (List Final) :=
  (later l m).orElse (fun _ => early l m b)

-- coverage: 5.4.76 | eye_convergence | Non-anatomical akṣi gets ac, converging on the same local stem as ṣac in the bodily reading.
-- coverage: 5.4.113 | eye_convergence | Anatomical akṣi selects ṣac with the technical difference preserved even before accent or feminine formation.
-- connects: Panini.Batch.B118 | Panini.Batch.B120 | eye_convergence | The eye sense dispatches complementary affix decisions whose visible stem is identical.
theorem eye_convergence (l : String) (b : Bool) :
    specific l .aksi b = some [⟨"akṣa", some (if b then .zac else .ac)⟩] := by
  cases b <;> rfl

theorem special_ac (l : String) (h : l ∈ B121.trio) :
    later l .sakthi = some [⟨"sakthi", none⟩, ⟨"saktha", some .ac⟩] ∧
    later l .hali = some [⟨"hali", none⟩, ⟨"hala", some .ac⟩] := by
  simp only [later, acOption, B121.binary, h, if_true]
  exact ⟨rfl, rfl⟩

-- coverage: 5.4.121 | thigh_priority | After nañ, dus and su the optional ac prescription supersedes the anatomical ṣac candidate as a whole.
-- connects: Panini.Batch.B120 | Panini.Batch.B121 | thigh_priority | The anatomical reading licenses ṣac in isolation. The later binary rule supplies bare and ac instead on exactly three first members.
theorem thigh_priority (l : String) :
    early l .sakthi true = some [⟨"saktha", some .zac⟩] ∧
    specific l .sakthi true =
      if l ∈ B121.trio then some [⟨"sakthi", none⟩, ⟨"saktha", some .ac⟩]
      else some [⟨"saktha", some .zac⟩] := by
  refine ⟨rfl, ?_⟩
  by_cases h : l ∈ B121.trio
  · rw [specific, (special_ac l h).1, if_pos h]
    rfl
  · simp only [specific, later, acOption, B121.binary, if_neg h]
    rfl

/-! ## Closing the residual domain -/

def number : B018.Vacana → B122.Count
  | .eka => .one | .dvi => .two | .bahu => .many

def boundary (l : String) (m : Member) (v : B018.Vacana) (p : Profile) : B122.Compound :=
  { left := [l], right := m.stem, count := number v,
    sense := if p.name then .name else .plain }

def from122 (e : B122.Ending) : Final :=
  ⟨e.stem, if e.marker = some 'p' then some .kap else none⟩

def external (l : String) (m : Member) (v : B018.Vacana) (p : Profile) : List Final :=
  (specific l m p.anatomical).getD ((B122.kapChoices (boundary l m v p)).map from122)

def kap (m : Member) : Final := ⟨m.stem, some .kap⟩
def bare (m : Member) : Final := ⟨m.stem, none⟩

/-- An independent classification of the earlier prescriptions. The
two lexical tests for optional ac and the anatomical test can overlap. -/
def occupied (l : String) (m : Member) (b : Bool) : Prop :=
  m = .aksi ∨ (m = .sakthi ∧ b = true) ∨
    ((m = .sakthi ∨ m = .hali) ∧ l ∈ B121.trio)

theorem earlier_iff (l : String) (m : Member) (b : Bool) :
    (specific l m b).isSome = true ↔ occupied l m b := by
  cases m <;> cases b <;> by_cases h : l ∈ B121.trio <;>
    simp only [specific, later, acOption, B121.binary, if_pos, if_neg, h, occupied] <;>
    simp <;> first | rfl | contradiction | exact Bool.false_ne_true

theorem no_specific_kap (l : String) (m : Member) (b : Bool) (es : List Final)
    (h : specific l m b = some es) : kap m ∉ es := by
  cases m <;> cases b <;> by_cases ht : l ∈ B121.trio <;>
    simp only [specific, later, acOption, B121.binary, ht, if_true, if_false] at h
  all_goals first
    | contradiction
    | injection h with he
      rw [← he]
      decide

/-- Effective kap gate after the specific stage. -/
theorem kap_gate (l : String) (m : Member) (v : B018.Vacana) (p : Profile) :
    let c := boundary l m v p
    kap m ∈ external l m v p ↔
      ¬ occupied l m p.anatomical ∧ B122.prohibits c = false ∧
        (B122.required c = true ∨ B122.isName c.sense = false) := by
  dsimp only
  rw [external, ← earlier_iff]
  cases h : specific l m p.anatomical with
  | some es => simp [no_specific_kap l m p.anatomical es h]
  | none =>
    unfold B122.kapChoices
    (repeat' split) <;>
      simp_all [from122, kap, B122.bare, B122.withKap, boundary]

theorem kap_tests (l : String) (m : Member) (v : B018.Vacana) (p : Profile) :
    let c := boundary l m v p
    B122.prohibits c = decide (m = .sreyas ∨ m = .sreyasi) ∧
    B122.required c = decide (m = .uras ∨ (m = .nau ∧ v = .eka) ∨ m = .kumari ∨ m = .sreyasi) ∧
    B122.isName c.sense = p.name := by
  obtain ⟨b, n⟩ := p
  cases n <;> cases m <;> cases v <;> exact ⟨rfl, rfl, rfl⟩

-- coverage: 5.4.151 | kap_iff | The uras group includes nau only when its internal number is singular. Non-singular nau can still take residual kap.
-- coverage: 5.4.153 | kap_iff | The lexical nadī example kumārī keeps a specific prescription even in names.
-- coverage: 5.4.154 | kap_iff | Only a compound with no prior specific prescription can use the residual kap option.
-- coverage: 5.4.155 | kap_iff | Naming blocks the residual licence but leaves obligatory kap intact.
-- coverage: 5.4.156 | kap_iff | The comparative pair śreyas and śreyasī excludes both ordinary and specifically prescribed kap.
-- connects: Panini.Batch.B121 | Panini.Batch.B122 | kap_iff | Prior optional ac excludes residual kap even with an unchanged right stem. Number, naming and comparative filters remain active on the other branches.
theorem kap_iff (l : String) (m : Member) (v : B018.Vacana) (p : Profile) :
    kap m ∈ external l m v p ↔
      ¬ occupied l m p.anatomical ∧ (m ≠ .sreyas ∧ m ≠ .sreyasi) ∧
      (m = .uras ∨ (m = .nau ∧ v = .eka) ∨ m = .kumari ∨ p.name = false) := by
  obtain ⟨hp, hr, hn⟩ := kap_tests l m v p
  have h := kap_gate l m v p
  dsimp only at h
  rw [h, hp, hr, hn]
  by_cases e : m = .sreyasi <;> simp [e, or_assoc]

/-- The choice of retaining the stem after an ac prescription differs
from a plain unlicensed stem. A fresh kap pass predicts an extra form. -/
theorem false_reentry (l : String) (v : B018.Vacana) (h : l ∈ B121.trio) :
    external l .hali v {} = [bare .hali, ⟨"hala", some .ac⟩] ∧
    external l .sakthi v {anatomical := true} = [bare .sakthi, ⟨"saktha", some .ac⟩] ∧
    (B122.kapChoices (boundary l .hali v {})).map from122 = [kap .hali, bare .hali] ∧
    kap .hali ∉ external l .hali v {} := by
  have a : external l .hali v {} = [bare .hali, ⟨"hala", some .ac⟩] := by
    rw [external, specific, (special_ac l h).2]
    rfl
  refine ⟨a, ?_, ?_, ?_⟩
  · rw [external, specific, (special_ac l h).1]
    rfl
  · cases v <;> rfl
  · rw [a]
    decide

/-! ## Composing the two stages -/

def finish (r : Reading) (v : B018.Vacana) (p : Profile) (pair : B023.Pair) : List Final :=
  match r with
  | .internalGenitive => internal pair
  | .externalOwner _ =>
    match member? pair.2 with
    | some m => external pair.1 m v p
    | none => []

abbrev Result := B023.Pair × Final

def derive (q : Input) (r : Reading) (p : Profile := {}) : List Result :=
  (classify q r).flatMap fun pair => (finish r q.headNumber p pair).map (pair, ·)

def pieces (x : Result) : List String := x.1.1 :: x.2.pieces

theorem derive_iff (q : Input) (r : Reading) (p : Profile) (pair : B023.Pair) (f : Final) :
    (pair, f) ∈ derive q r p ↔ Tatpurusha.linked q = true ∧ viable q r ∧
      pair = ordered q r ∧ f ∈ finish r q.headNumber p pair := by
  rw [derive, List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, hf⟩
    obtain ⟨x, hx, eq⟩ := List.mem_map.mp hf
    cases eq
    obtain ⟨hc, hv, ho⟩ := (classify_iff q r _).mp ha
    exact ⟨hc, hv, ho, hx⟩
  · rintro ⟨hc, hv, ho, hf⟩
    exact ⟨pair, (classify_iff ..).mpr ⟨hc, hv, ho⟩,
      List.mem_map.mpr ⟨f, hf, rfl⟩⟩

-- coverage: 2.2.31 | rajan_final_iff | The reversed danta genitive prevents application of ṭac to a now nonfinal rājan.
-- connects: Panini.Derivation.Tatpurusha | Panini.Batch.B119 | rajan_final_iff | Recover from an actual ṭac result both the link and the absence of the danta reversal in this ordinary genitive class.
theorem rajan_final_iff (q : Input) (h : q.head = "rājan") :
    ((q.dep, q.head), ⟨"rāja", some .tac⟩) ∈ derive q .internalGenitive ↔
      Tatpurusha.linked q = true ∧ q.dep ≠ "danta" := by
  rw [derive_iff]
  by_cases e : q.dep = "danta"
  · simp [ordered, Tatpurusha.ordered, h, e, show "danta" ≠ "rājan" by decide]
  · simp [ordered, viable, Tatpurusha.ordered, h, e, finish, (internal_series _).1]

-- connects: Panini.Batch.B023 | Panini.Batch.B122 | owner_kap_iff | The suffix reveals a connected pair with a distinct external target and an eligible lexical, number and naming profile.
theorem owner_kap_iff (q : Input) (t : Nat) (p : Profile) (m : Member)
    (h : q.head = m.stem) :
    ((q.dep, q.head), kap m) ∈ derive q (.externalOwner t) p ↔
      Tatpurusha.linked q = true ∧ (t ≠ q.dependentId ∧ t ≠ q.governorId) ∧
      ¬ occupied q.dep m p.anatomical ∧ (m ≠ .sreyas ∧ m ≠ .sreyasi) ∧
      (m = .uras ∨ (m = .nau ∧ q.headNumber = .eka) ∨ m = .kumari ∨ p.name = false) := by
  rw [derive_iff]
  simp only [ordered, viable, finish, h, member_roundtrip, true_and, kap_iff]

/-- Shared right-member sound alone cannot determine the relation or
the suffix. For the second reading assume the internal members suitably
describe the external possessor. This is a test of consequences of the
two input analyses, without a claim about their relative frequency. -/
-- coverage: 5.4.98 | thigh_convergence | Mṛga and sakthi give ṭac on the connected genitive reading, preserving its distinction from anatomical ṣac.
-- connects: Panini.Batch.B119 | Panini.Batch.B120 | thigh_convergence | A genitive and a possessive description can have a shared right stem saktha with different affixes.
theorem thigh_convergence (q : Input) (t : Nat) (h : q.dep = "mṛga") (k : q.head = "sakthi")
    (hl : Tatpurusha.linked q = true) (he : t ≠ q.dependentId ∧ t ≠ q.governorId)
    (f : Final) :
    (((q.dep, q.head), f) ∈ derive q .internalGenitive ↔ f = ⟨"saktha", some .tac⟩) ∧
    (((q.dep, q.head), f) ∈ derive q (.externalOwner t) {anatomical := true} ↔
      f = ⟨"saktha", some .zac⟩) := by
  rw [derive_iff, derive_iff]
  simp only [hl, ordered, Tatpurusha.ordered, viable, and_iff_right he, h, k, true_and,
    if_neg (show ("mṛga", "sakthi") ≠ ("danta", "rājan") by decide)]
  exact ⟨List.mem_singleton, List.mem_singleton⟩

theorem mandatory_kap_iff (l : String) (m : Member) (v : B018.Vacana) (p : Profile) :
    external l m v p = [kap m] ↔
      m = .uras ∨ (m = .nau ∧ v = .eka) ∨ m = .kumari := by
  constructor
  · intro h
    have hk : kap m ∈ external l m v p := by simp [h]
    obtain ⟨free, ⟨_, hs⟩, _⟩ := (kap_iff l m v p).mp hk
    have hn : specific l m p.anatomical = none := by
      have hn := mt (earlier_iff l m p.anatomical).mp free
      simpa using hn
    have req : B122.required (boundary l m v p) = true := by
      rw [external, hn] at h
      unfold B122.kapChoices at h
      (repeat' split at h) <;> simp_all [from122, B122.bare, kap]
    rw [(kap_tests l m v p).2.1] at req
    simpa [hs] using req
  · rintro (rfl | ⟨rfl, rfl⟩ | rfl) <;> obtain ⟨b,n⟩ := p <;> cases n
    all_goals first | rfl | cases v <;> rfl

/-! ## Executable controls on both sides of the classification -/

theorem order_controls :
    let teeth := {Tatpurusha.sample "danta" "rājan" with depNumber := B018.Vacana.bahu}
    let friend := Tatpurusha.sample "rājan" "sakhi"
    internal (teeth.dep, teeth.head) = [⟨"rāja", some .tac⟩] ∧
    derive teeth .internalGenitive = [(("rājan", "danta"), ⟨"danta", none⟩)] ∧
    derive friend .internalGenitive = [(("rājan", "sakhi"), ⟨"sakha", some .tac⟩)] ∧
    derive {friend with graph := []} .internalGenitive = [] := by
  decide

theorem owner_controls :
    let thigh := Tatpurusha.sample "su" "sakthi"
    let fame := Tatpurusha.sample "viśva" "yaśas"
    let chest := Tatpurusha.sample "vyūḍha" "uras"
    let owner := Reading.externalOwner 7
    (derive thigh owner {anatomical := true}).map pieces =
      [["su", "sakthi"], ["su", "saktha"]] ∧
    (derive fame owner).map pieces = [["viśva", "yaśas", "ka"], ["viśva", "yaśas"]] ∧
    (derive fame owner {name := true}).map pieces = [["viśva", "yaśas"]] ∧
    (derive chest owner).map pieces = [["vyūḍha", "uras", "ka"]] ∧
    derive chest (.externalOwner chest.governorId) = [] ∧
    derive {chest with graph := []} owner = [] := by
  decide

end Panini.Derivation.Samasanta
