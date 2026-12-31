import Panini.Whole.AdhyaTriples

/-!
# Small, checkable explanations of failure

Each relevant degree gets either a blocking target or a success.
Repeated readings, repeated targets and their order are immaterial
to the success test. The list order can affect the witness returned.
-/

namespace Panini.Whole.Adhya
open Nitya (Level)

def obstruction (x : Input) (l : Level) :=
  x.scene.targets.find? fun i => ! has x i l

def relevant (x : Input) (fixed : Bool) :=
  levels.filter fun l => !fixed || x.tones.length == count x.quality l

def report (x : Input) (fixed : Bool) :=
  (relevant x fixed).map fun l => (l,obstruction x l)

theorem small_report (x : Input) (f : Bool) :
    (report x f).length ≤ if f then 2 else 3 := by
  rw [report,List.length_map]
  cases f
  · exact List.filter_sublist.length_le
  · cases e : x.quality <;>
      by_cases a : x.tones.length = 2 <;> by_cases b : x.tones.length = 4 <;>
      by_cases c : x.tones.length = 6 <;>
        simp [relevant,levels,e,count,a,b,c] <;> omega

theorem blocker (x : Input) (f : Bool) (l : Level) (i : Nat)
    (h : (l,some i) ∈ report x f) : i ∈ x.scene.targets ∧ ¬ Supports x i l := by
  obtain ⟨_,_,j,k⟩ := (show ∃ y, y ∈ relevant x f ∧ y = l ∧ obstruction x y = some i from
    by simpa only [report,List.mem_map,Prod.mk.injEq] using h)
  subst l
  unfold obstruction at k
  have g := List.find?_some k
  exact ⟨List.mem_of_find?_eq_some k,fun b => by simp [(supports ..).mpr b] at g⟩

theorem clear (x : Input) (f : Bool) (l : Level) :
    (l,none) ∈ report x f ↔ (f = false ∨ Align x l) ∧ Common x l := by
  have p : l ∈ levels := by cases l <;> decide
  have k : obstruction x l = none ↔ Common x l := by
    rw [obstruction,List.find?_eq_none]
    simp [Common,← supports]
  simp [report,relevant,Align]
  exact ⟨by rintro ⟨_,⟨_,a⟩,rfl,b⟩; exact ⟨a,k.mp b⟩,
    fun ⟨a,b⟩ => ⟨_,⟨p,a⟩,rfl,k.mpr b⟩⟩

theorem explains (x : Input) (a f : Bool) (h : Background x) :
    (if f then Any x a else Blind x a) ↔ ∃ l, (l,none) ∈ report x f := by
  cases f <;> simp [enabled,blind_iff,h,clear]

theorem sharp_two (a : Bool) :
    Background triangle ∧
    (∀ i ∈ triangle.scene.targets, ∃ l, Align triangle l ∧ Supports triangle i l) ∧
    ¬Any triangle a := by
  obtain ⟨b,_,e⟩ := sharp_three a
  refine ⟨b,?_,fun h => e ⟨triangle.tones,h⟩⟩
  intro i k
  have j := k
  change i ∈ [1,2,3] at j
  simp only [List.mem_cons,List.not_mem_nil,or_false] at j
  rcases j with rfl|rfl|rfl
  · exact ⟨.more,rfl,(triangle_row _ k _).mpr (by decide)⟩
  · exact ⟨.most,rfl,(triangle_row _ k _).mpr (by decide)⟩
  · exact ⟨.more,rfl,(triangle_row _ k _).mpr (by decide)⟩

end Panini.Whole.Adhya
