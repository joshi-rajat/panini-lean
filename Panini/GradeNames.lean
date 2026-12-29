import Panini.Derivation.Homogeneity
import Panini.Derivation.GradeDomain
import Panini.Derivation.AccentTime

/-!
# Testing the two sides of t in the grade definitions

Use a supplied analysis of ād-aiC and ad-eṄ. Expand their right
members from the literal sound table. Test same-duration reference
on all 168 units of Homogeneity, with and without the joint ṛ/ḷ
convention. Accent and nasality vary. The citation of long ā fixes
its quantity independently in this reading. We do not vary whether
an input arose through an earlier substitution. The grade is a name
of each individual vowel in this model.

The Kāśikā distinguishes the role of t for aiC in the first definition
from its role on both sides in the second. The switches below remove
these restrictions experimentally. Protraction is a single category.
A separate four-mātrā quantity and the derivation of the Sanskrit
wording from recitation are outside the model.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.1.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.2.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.70.htm
-/

namespace Panini.GradeNames
open Batch
open B001 (Grade)
open B200 (Nucleus Quantity Accent)

abbrev Item := Derivation.Homogeneity.Unit
abbrev allUnits := Derivation.Homogeneity.inventory

def targets : Grade → List Sound
  | .vrddhi => decode .ai 4
  | .guna => decode .e 3

def cite (liquids fixedTime : Bool) (src : Sound) (q : Quantity) (x : Item) :=
  Derivation.Homogeneity.covers liquids (if fixedTime then .tapara else .className)
    (.voice ⟨src,q,.udatta,false⟩) x

def applies (liquids left right : Bool) (g : Grade) (x : Item) : Bool :=
  let first := match g with
    | .vrddhi => cite liquids true .a .long x
    | .guna => cite liquids left .a .short x
  first || (targets g).any fun src => cite liquids right src .long x

def projected (x : Item) :=
  (Derivation.Homogeneity.forget x).bind Derivation.GradeDomain.gradeOfPhone

def truth : Grade → Item → Bool
  | .guna, .voice n =>
    (n.base == .a && n.quantity == .short) ||
    ((n.base == .e || n.base == .o) && n.quantity == .long)
  | .vrddhi, .voice n =>
    (n.base == .a || n.base == .ai || n.base == .au) && n.quantity == .long
  | _, .segment _ => false

set_option maxRecDepth 4096 in
-- coverage: 1.1.1 | agreement | Derive the vṛddhi test from ā and aiC on the 168-unit accent, quantity and nasality inventory, including protraction.
-- coverage: 1.1.2 | agreement | Derive the guṇa test from short a and eṄ over the same inventory, also ruling out consonants and protracted vowels.
-- connects: Panini.Derivation.Homogeneity | Panini.Derivation.GradeDomain | agreement | On every inventory unit the duration-restricted citations and a projection to the 46-phone classifier have the same extension.
theorem agreement (liquids : Bool) (g : Grade) :
    ∀ x ∈ allUnits,
      applies liquids true true g x = truth g x ∧
      (truth g x = true ↔ projected x = some g) := by
  cases liquids <;> cases g <;> decide +kernel


def Agrees (liquids left right : Bool) (g : Grade) :=
  ∀ x ∈ allUnits, applies liquids left right g x = truth g x

def longA : Item := .voice ⟨.a,.long,.anudatta,false⟩

def prolonged : Grade → Item
  | .vrddhi => .voice ⟨.ai,.protracted,.svarita,true⟩
  | .guna => .voice ⟨.e,.protracted,.svarita,true⟩

private theorem right_required (liquids left : Bool) (g : Grade) :
    ¬ Agrees liquids left false g := by
  intro h
  have bad := h (prolonged g) (by cases g <;> decide +kernel)
  have ne : applies liquids left false g (prolonged g) ≠ truth g (prolonged g) := by
    cases liquids <;> cases left <;> cases g <;> decide
  exact ne bad

private theorem left_required (liquids right : Bool) :
    ¬ Agrees liquids false right .guna := by
  intro h
  have bad := h longA (by decide +kernel)
  have ne : applies liquids false right .guna longA ≠ truth .guna longA := by
    cases liquids <;> cases right <;> decide
  exact ne bad

-- coverage: 1.1.1 | scope_iff | With the first ā held long, restricting the following aiC is necessary and sufficient. A protracted ai separates the two readings.
-- coverage: 1.1.2 | scope_iff | The short a and following eṄ both need the duration test. Long ā and protracted e detect the omissions independently.
-- coverage: 1.1.70 | scope_iff | Characterize which sides of t must be time-restricted to recover the two grade definitions on the full 168-unit sample.
-- connects: Panini.Derivation.Homogeneity | Panini.Batch.B001 | scope_iff | Compare the scopes of equal-duration reference on all marked variants of the two grade names.
theorem scope_iff (liquids left right : Bool) (g : Grade) :
    Agrees liquids left right g ↔ right = true ∧ (g = .vrddhi ∨ left = true) := by
  constructor
  · intro h
    constructor
    · cases right
      · exact False.elim (right_required liquids left g h)
      · rfl
    · cases g with
      | vrddhi => exact Or.inl rfl
      | guna =>
        cases left
        · exact False.elim (left_required liquids right h)
        · exact Or.inr rfl
  · rintro ⟨rfl, hg⟩ x hx
    rcases hg with rfl|rfl
    · exact (agreement liquids .vrddhi x hx).1
    · exact (agreement liquids g x hx).1

def admitted (left right : Bool) (g : Grade) :=
  allUnits.filter (applies false left right g)

set_option maxRecDepth 8192 in
theorem sizes (left right : Bool) :
    (admitted left right .vrddhi).length = 18 + (if right then 0 else 12) ∧
    (admitted left right .guna).length =
      18 + (if left then 0 else 12) + (if right then 0 else 12) := by
  cases left <;> cases right <;> decide +kernel


/-! ## From a supplied vowel and a half-mātrā register trace

Measure the trace and reject any base and quantity combination absent
from the pronunciation inventory. These are symbolic samples following
the specified contour convention, not recordings.
-/

def duration : B006.Quantity → Quantity
  | .hrasva => .short | .dirgha => .long | .pluta => .protracted

def accent : B006.Accent → Accent
  | .udatta => .udatta | .anudatta => .anudatta | .svarita => .svarita

def unitOf (src : Sound) (q : B006.Quantity) (a : B006.Accent) (nasal : Bool) : Item :=
  .voice ⟨src,duration q,accent a,nasal⟩

def hear (src : Sound) (trace : List B006.Register) (nasal : Bool) : Option Item := do
  let (q,a) ← Derivation.AccentTime.measure src trace
  guard (duration q ∈ Derivation.Homogeneity.durations src)
  return unitOf src q a nasal

def eligible : Grade → Sound → B006.Quantity → Prop
  | .vrddhi, src, q => (src = .a ∨ src = .ai ∨ src = .au) ∧ q = .dirgha
  | .guna, src, q =>
    (src = .a ∧ q = .hrasva) ∨ ((src = .e ∨ src = .o) ∧ q = .dirgha)

private theorem truth_iff (g : Grade) (src : Sound) (q : B006.Quantity)
    (a : B006.Accent) (nasal : Bool) :
    truth g (unitOf src q a nasal) = true ↔ eligible g src q := by
  cases g <;> cases q <;> simp [truth,unitOf,duration,eligible,or_assoc]

private theorem valid (g : Grade) (src : Sound) (q : B006.Quantity)
    (h : eligible g src q) :
    src ∈ decode .a 4 ∧ duration q ∈ Derivation.Homogeneity.durations src := by
  cases g with
  | vrddhi =>
    rcases h with ⟨a|a|a,b⟩ <;> subst src <;> subst q <;> decide
  | guna =>
    rcases h with ⟨a,b⟩|⟨a|a,b⟩ <;> subst src <;> subst q <;> decide

private theorem item_in (src : Sound) (q : B006.Quantity) (a : B006.Accent)
    (nasal : Bool) (hv : src ∈ decode .a 4)
    (hd : duration q ∈ Derivation.Homogeneity.durations src) :
    unitOf src q a nasal ∈ allUnits := by
  apply List.mem_append_left
  exact List.mem_map_of_mem ((Derivation.Homogeneity.member_vocalic
    ⟨src,duration q,accent a,nasal⟩).mpr ⟨hv,hd⟩)

private theorem measured (src : Sound) (trace : List B006.Register) (nasal : Bool)
    (q : B006.Quantity) (a : B006.Accent)
    (h : Derivation.AccentTime.measure src trace = some (q,a)) :
    hear src trace nasal =
      if duration q ∈ Derivation.Homogeneity.durations src
      then some (unitOf src q a nasal) else none := by
  by_cases hd : duration q ∈ Derivation.Homogeneity.durations src <;>
    simp [hear,h,guard,hd]

-- coverage: 1.1.1 | trace_iff | Over every finite trace of high and low samples, vṛddhi is recognized just on the three specified long nuclei with an accepted contour.
-- coverage: 1.1.2 | trace_iff | Characterize guṇa on all register traces by short a or long e or o and the complete contour of the corresponding duration.
-- coverage: 1.2.27 | trace_iff | The inferred quantity must fit the cited grade, the base and the whole half-mātrā trace.
-- connects: Panini.Derivation.AccentTime | Panini.Derivation.Homogeneity | trace_iff | Recover quantity and pitch first, then apply a same-duration reference without erasing nasal features.
theorem trace_iff (liquids : Bool) (g : Grade) (src : Sound)
    (trace : List B006.Register) (nasal : Bool) :
    (hear src trace nasal).any (applies liquids true true g) = true ↔
    ∃ q a, eligible g src q ∧ trace = B006.contour q a := by
  constructor
  · intro h
    cases hm : Derivation.AccentTime.measure src trace with
    | none => simp [hear,hm] at h
    | some pair =>
      obtain ⟨q,a⟩ := pair
      obtain ⟨hv,eq⟩ := (Derivation.AccentTime.measure_iff ..).mp hm
      rw [measured src trace nasal q a hm] at h
      split at h
      · rename_i hd
        have ok := (agreement liquids g _ (item_in src q a nasal hv hd)).1
        exact ⟨q,a,(truth_iff g src q a nasal).mp (ok ▸
          (show applies liquids true true g (unitOf src q a nasal) = true from h)),eq⟩
      · contradiction
  · rintro ⟨q,a,token,eq⟩
    have hv := valid g src q token
    have hm := (Derivation.AccentTime.measure_iff src trace q a).mpr ⟨hv.1,eq⟩
    rw [measured src trace nasal q a hm,if_pos hv.2]
    exact (agreement liquids g _ (item_in src q a nasal hv.1 hv.2)).1.trans
      ((truth_iff g src q a nasal).mpr token)

/-- On accepted contours the two names are mutually exclusive.
This does not assume a priority between the two definitions. -/
theorem exclusive (liquids : Bool) (src : Sound)
    (trace : List B006.Register) (nasal : Bool) :
    ¬ ((hear src trace nasal).any (applies liquids true true .guna) = true ∧
      (hear src trace nasal).any (applies liquids true true .vrddhi) = true) := by
  rw [trace_iff,trace_iff]
  rintro ⟨⟨q,a,first,e⟩,⟨u,b,second,f⟩⟩
  have h := (Derivation.AccentTime.measure_iff ..).mpr ⟨(valid _ _ _ first).1,e⟩
  have k := (Derivation.AccentTime.measure_iff ..).mpr ⟨(valid _ _ _ second).1,f⟩
  rw [h] at k
  cases k
  rcases second with ⟨rfl|rfl|rfl,rfl⟩ <;> simp [eligible] at first

theorem controls :
    (hear .a [.high,.low] true).any (applies false true true .guna) = true ∧
    (hear .a [.high,.low,.low,.low] false).any (applies true true true .vrddhi) = true ∧
    hear .ai [.low,.low] false = none ∧
    hear .a [.high,.low,.low] true = none ∧
    hear .ai [.high,.high,.high,.high,.high,.high] true ≠ none ∧
    (hear .ai [.high,.high,.high,.high,.high,.high] true).any
      (applies false true true .vrddhi) = false := by decide +kernel

end Panini.GradeNames
