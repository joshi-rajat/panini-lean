import Panini.Whole.AdhyaStem

/-!
# Comparison readings must agree across the whole extension

Each referent may have several independently supplied descriptions.
A bare description is explicit. Missing evidence never counts as a
bare description. Different frames may support the same suffix.
-/

namespace Panini.Whole.Adhya
open Batch Certified
open Nitya (Scale Level level)

structure Input where
  scene : Vipsa.Scene
  quality : Quality
  lexicon : B006.Lexicon
  readings : List (Nat × Option Scale)
  command : Naya.Input
  prior : List CaseAssignment.Expression := []
  tones : B183.Contour

def Supports (x : Input) (i : Nat) (l : Level) :=
  ∃ s, (i,s) ∈ x.readings ∧ Nitya.Above s ∧ l = level s

def has (x : Input) (i : Nat) (l : Level) :=
  x.readings.any fun (j,s) =>
    i == j && (stems x.quality s).contains (form x.quality l)

theorem unambiguous (q : Quality) (l k : Level) : form q l = form q k ↔ l = k := by
  cases q <;> cases l <;> cases k <;> decide

theorem produced (q : Quality) (s : Option Scale) (l : Level) :
    form q l ∈ stems q s ↔ Nitya.Above s ∧ l = level s := by
  classical
  rw [realization]
  split <;> simp_all [unambiguous]

theorem supports (x : Input) (i : Nat) (l : Level) :
    has x i l = true ↔ Supports x i l := by
  simp [has,Supports,List.any_eq_true,produced,and_assoc]
  constructor
  · rintro ⟨_,s,m,rfl,k⟩
    exact ⟨s,m,k⟩
  · rintro ⟨s,m,k⟩
    exact ⟨_,_,m,rfl,k⟩

def levels : List Level := [.bare,.more,.most]
def Common (x : Input) (l : Level) := ∀ i ∈ x.scene.targets, Supports x i l

def shared (x : Input) :=
  levels.filter fun l => x.scene.targets.all fun i => has x i l

theorem agreement (x : Input) (l : Level) : l ∈ shared x ↔ Common x l := by
  have m : l ∈ levels := by cases l <;> decide
  simp [shared,m,List.all_eq_true,supports,Common]

theorem witnesses {x : Input} {l : Level} (h : Common x l) {i : Nat}
    (m : i ∈ x.scene.targets) :
    ∃ s, (i,s) ∈ x.readings ∧ form x.quality l ∈ stems x.quality s := by
  obtain ⟨s,k,f⟩ := h i m
  exact ⟨_,k,(produced ..).mpr f⟩

theorem disjoint {x : Input} {i j : Nat} (a : i ∈ x.scene.targets)
    (b : j ∈ x.scene.targets) (h : ∀ l, Supports x i l → ¬Supports x j l) : shared x = [] := by
  by_cases k : shared x = []
  · exact k
  obtain ⟨l,m⟩ := List.exists_mem_of_ne_nil _ k
  have d := (agreement ..).mp m
  exact (h l (d i a) (d j b)).elim

end Panini.Whole.Adhya
