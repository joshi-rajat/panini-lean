import Panini.Whole.CountForm

/-!
# Checking the three shared adverbs by two routes

The general affix test treats exact pañca as a numeral with value
five. Compare it to the branch that reads the spelling directly.
The independently supplied window is immaterial for exact numerals.
-/

namespace Panini.Whole.Repetition
open Batch B115
open Derivation.KrtCases (Numeral)
open Certified.PrefixMeanings (Edit)

def exactInput (m : Numeral) (s : CountScope) (es : List Event) (w : Nat) : Request :=
  ⟨match m with | .two => .dvi | .three => .tri | .five => .otherSankhya,m.value,es,s,w⟩

def suffix : Numeral → Edit
  | .two | .three => .append .suc
  | .five => .append .krtvasuc

def Matches (m : Numeral) (s : CountScope) (es : List Event) :=
  s = .frequency ∧ es.length = m.value ∧ Uniform es

theorem multiple (m : Numeral) (s : CountScope) (es : List Event) (w : Nat) :
    Many (exactInput m s es w) ↔ Matches m s es := by
  have u : 2 ≤ m.value := by cases m <;> decide
  have len (e : es.length = m.value) : 2 ≤ es.length := e.symm ▸ u
  have a : amount (exactInput m s es w) = m.value := by cases m <;> rfl
  have p : (exactInput m s es w).numeral ≠ .nonNumeral := by cases m <;> simp [exactInput]
  rw [Many,a,and_iff_right p]
  exact ⟨fun ⟨h,e,_,v⟩ => ⟨h,e,v⟩,fun ⟨h,e,v⟩ => ⟨h,e,len e,v⟩⟩

theorem grant (m : Numeral) (s : CountScope) (es : List Event) (w : Nat) (a : Edit) :
    Allows (exactInput m s es w) a ↔ Matches m s es ∧ a = suffix m := by
  rw [Allows,multiple]
  cases m <;> simp [Once,Small,Dense,exactInput,suffix]

theorem result (m : Numeral) (s : CountScope) (es : List Event) (w : Nat) :
    edits (exactInput m s es w) =
      if s = .frequency ∧ homogeneous es = true ∧ es.length = m.value then [suffix m] else [] := by
  have hg : (s = .frequency ∧ homogeneous es = true ∧ es.length = m.value) ↔
      Matches m s es := by
    cases es with
    | nil =>
      cases m <;> simp [Matches,homogeneous,Derivation.KrtCases.Numeral.value]
    | cons x es =>
      have he : homogeneous (x :: es) = true ↔ Uniform (x :: es) := by
        simp only [homogeneous,List.all_eq_true,decide_eq_true_eq]
        constructor
        · intro h
          have a : ∀ y ∈ x :: es, y.actor = x.actor ∧ y.action = x.action := by
            simp
            exact h
          exact fun y hy z hz =>
            ⟨(a y hy).1.trans (a z hz).1.symm,(a y hy).2.trans (a z hz).2.symm⟩
        · exact fun h y hy => h y (List.mem_cons_of_mem _ hy) x List.mem_cons_self
      simp [Matches,he,and_left_comm,and_comm,and_assoc]
  split
  · rename_i h
    apply UniqueRow.singleton (order _).1
    intro a
    rw [edits_iff,grant,and_iff_right (hg.mp h)]
  · rename_i h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a p
    exact h (hg.mpr (((edits_iff ..).trans (grant ..)).mp p).1)

def sounded (m : Numeral) (s : CountScope) (es : List Event) (w : Nat) (spoken : Bool) :=
  if spoken then
    (adverbs (exactInput m s es w) [] .first .sg).flatMap fun a =>
      if a = suffix m then (before m).toList else []
  else []

-- connects: Panini.Whole.CountForm | Panini.Derivation.KrtCases | agrees | The independently marked count expression has exactly the same pre-sandhi word on every occurrence list in the three-numeral intersection.
theorem agrees (m : Numeral) (s : CountScope) (es : List Event) (w : Nat) (spoken : Bool) :
    sounded m s es w spoken = (Derivation.KrtCases.adverb m s es spoken).toList := by
  rw [sounded,retained,result,Derivation.KrtCases.adverb]
  simp only [Derivation.KrtCases.counted]
  have h : m.base ++ (if m.suffix = .suc then "s" else "kṛtvas") = form m := by
    cases m <;> rfl
  rw [h]
  by_cases a : s = .frequency ∧ homogeneous es = true ∧ es.length = m.value <;>
    cases spoken <;> simp [a,removed]

end Panini.Whole.Repetition
