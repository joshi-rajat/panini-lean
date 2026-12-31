import Panini.Whole.TimedIkChoice

/-!
# What information must still reach the junction?

Class membership can be computed after identifying vocalic ṛ and ḷ.
It does not follow that a vowel event itself can be replaced by this
identifier. Compare actual emitted phones, forgetting the rule name.
The tests below are requests to the timed model, not audio experiments.
-/

namespace Panini.Whole.TimedIk
open Certified Batch B126
open Initial (Vowel)

def display (t : Timing) (x : Left) (z : Vowel) :=
  (run t x z).map Prod.snd

def merged (x : Left) : Left :=
  if x = .vocalicL then .vocalicR else x

theorem same_time (t : Timing) (x : Left) :
    ticks t (merged x).vowel = ticks t x.vowel := by cases x <;> rfl

-- connects: Panini.Whole.RecitalFamily | Panini.Whole.TimedIkPlace | as_class | The two liquid inputs to the contact survive exactly the same selected inventory tests.
theorem as_class {p : Code} (h : p ∈ inventory) (x : Left) :
    inGroup p (merged x).vowel.base = inGroup p x.vowel.base := by
  rw [Bool.eq_iff_iff,lookup h,lookup h]
  apply Recital.exchange h
  cases x <;> rfl

theorem coincidence (x : Left) (z : Vowel) :
    (selected (merged x) z).2 = (selected x z).2 ↔
      x ≠ .vocalicL ∨ z = .«ṛ» ∨ z = .«ṝ» ∨ z = .«ḷ» := by
  by_cases e : x = .vocalicL
  · subst x
    simp only [selected,slide,picked]
    cases z <;> decide +kernel
  · simp [merged,e]

-- connects: Panini.Whole.TimedIkChoice | Panini.Whole.TimedIkContact | failure | Classifying the input and then discarding its identity changes precisely these joined vowel contacts.
theorem failure (t : Timing) (x : Left) (z : Vowel) :
    display t (merged x) z ≠ display t x z ↔
      Touch t x ∧ x = .vocalicL ∧ z ≠ .«ṛ» ∧ z ≠ .«ṝ» ∧ z ≠ .«ḷ» := by
  simp only [display,result,same_time,Touch]
  split
  · rename_i h
    simp [h,coincidence]
  · rename_i h
    simp [h]

def shortTest : Timing := ⟨0,0,3⟩
def longTest : Timing := ⟨0,0,5⟩

def probe (x : Left) := (display shortTest x .a,display longTest x .a)

theorem two_tests (x z : Left) : probe x = probe z ↔ x = z := by
  simp only [probe,display,result,selected,slide,picked]
  cases x <;> cases z <;> decide +kernel

/-- A single fixed timing cannot observe both input lengths.
At least two of the seven inputs must yield no change proposal. -/
theorem one_test (t : Timing) (z : Vowel) :
    ∃ x y : Left, x ≠ y ∧ display t x z = none ∧ display t y z = none := by
  by_cases e : Touch t .i
  · refine ⟨.ii,.uu,by decide,?_⟩
    have a : ¬Touch t .ii := by
      have f : t.next = t.onset + 2*(t.scale+1) + (t.scale+1) := e
      change ¬ t.next = t.onset + 4*(t.scale+1) + (t.scale+1)
      omega
    have b : ¬Touch t .uu := a
    unfold Touch at a b
    simp [display,result,a,b]
  · refine ⟨.i,.u,by decide,?_⟩
    have b : ¬Touch t .u := e
    unfold Touch at e b
    simp [display,result,e,b]

theorem contrast :
    display shortTest .vocalicR .a = some [.p .r,.p .a] ∧
    display shortTest .vocalicL .a = some [.p .l,.p .a] ∧
    display shortTest .vocalicL .«ṛ» = some [.rr] ∧
    display shortTest .vocalicR .«ṛ» = some [.rr] := by
  simp only [display,result,selected,slide,picked]
  decide +kernel

end Panini.Whole.TimedIk
