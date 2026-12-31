import Panini.Whole.ApproachAs
import Panini.Whole.EtiRead
import Panini.Whole.TimeEdge

/-!
# The object ending before the prefixed verb

In this fragment only praiti begins with a consonant. Pass real
onsets to the 8.3.23 test. The p alternative keeps the two effects
distinguishable even though one is written with m again.
-/

namespace Panini.Whole.Approach
open Batch Certified
open Panini.Whole.Repetition (normalized nasalText)

def lead (w : String) : Sound :=
  match w.data.head? with
  | some 'p' => .p
  | some 'u' => .u
  | _ => .a

def finalM (w : String) :=
  if Sibilants.finalM (Meal.nasal (lead w)) then (normalized (lead w)).map (fun r => "a" ++ nasalText r)
  else ["am"]

def lastTable (b : Eti.Left) := if b.word = "pra" then ["aṃ","am"] else ["am"]

def Last (w z : String) :=
  (¬ Sibilants.FinalMSpec (Meal.nasal (lead w)) ∧ z = "am") ∨
  (Sibilants.FinalMSpec (Meal.nasal (lead w)) ∧
    ∃ r, Consonants.wordNasalSpec (Oblation.nasalSite (lead w) r) ∧
    z = "a" ++ nasalText r)

theorem mRule (w z : String) : z ∈ finalM w ↔ Last w z := by
  have p : ∀ r, r ∈ normalized (lead w) ↔ Sibilants.FinalMSpec (Meal.nasal (lead w)) ∧
      Consonants.wordNasalSpec (Oblation.nasalSite (lead w) r) := by
    intro r
    rw [normalized,List.mem_filter,Oblation.nasal_iff]
    refine and_iff_right_of_imp ?_
    rintro ⟨f,h⟩
    have t := (Consonants.exactFinalAnusvara.iff_spec _).mpr h
    rw [Consonants.wordNasal,Consonants.nasalRun,Bool.and_eq_true,List.contains_iff] at t
    have e : lead w = .a ∨ lead w = .p ∨ lead w = .u := by unfold lead; split <;> simp
    rw [← Sibilants.exactFinalM.iff_spec] at f
    rcases e with e|e|e <;> rw [e] at f t ⊢ <;> first | contradiction | exact t.2
  unfold finalM
  split
  · rename_i h
    have j := (Sibilants.exactFinalM.iff_spec _).mp h
    simp [Last,List.mem_map,p,j,eq_comm]
  · rename_i h
    have j := mt (Sibilants.exactFinalM.iff_spec _).mpr h
    simp [Last,j]

theorem lastWord (b : Eti.Left) (h : Eti.Short b.word) :
    finalM (Eti.output b) = lastTable b := by
  obtain ⟨s,l⟩ := b
  change Eti.Short s at h
  rcases h with (rfl|rfl|rfl|rfl) <;> rfl

theorem lastSmall (b : Eti.Left) : Small (lastTable b) := by
  unfold lastTable
  split
  · exact .inr ⟨_,_,rfl,rfl,by decide⟩
  · exact .inl ⟨_,rfl⟩

end Panini.Whole.Approach
