import Panini.Whole.StriyaSlot

/-!
# Adding a case slot preserves derivations

A caller provides the actual base projection for each successful path.
The proof obligation is universal over the path list. Discharging it
also proves exact multiplicity, even for two histories with the same
pronunciation. No phonology is performed at this stage.
-/

namespace Panini.Whole.Striya
open Batch Certified Feminines
open B063 (Case Count)
variable {α : Type}

def attach (f : α → Base) (xs : List α) (c : Case) (n : Count) :=
  xs.flatMap fun x => (ending (f x) c n).map fun u => (x,u)

def Usable (f : α → Base) (xs : List α) :=
  ∀ x ∈ xs, Nominal (f x).source

theorem lift (f : α → Base) (xs : List α) (h : Usable f xs) (c : Case) (n : Count) :
    attach f xs c n = xs.map fun x => (x,B063.sup c n) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (ending (f x) c n).map (fun u => (x,u)) ++ attach f xs c n = _ :: _
    rw [ih (fun y m => h y (.tail _ m)),once _ c n (h x (.head _))]
    rfl

theorem reflect (f : α → Base) (xs : List α) (h : Usable f xs) (c : Case) (n : Count)
    (x : α) (u : String) :
    (x,u) ∈ attach f xs c n ↔ x ∈ xs ∧ u = B063.sup c n := by
  rw [lift f xs h]
  simp only [List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨_,m,rfl,e⟩
    exact ⟨m,e.symm⟩
  · rintro ⟨m,rfl⟩
    exact ⟨x,m,rfl,rfl⟩

theorem count (f : α → Base) (xs : List α) (h : Usable f xs) (c : Case) (n : Count) :
    (attach f xs c n).length = xs.length := by
  rw [lift f xs h,List.length_map]

theorem replay (s : Stem) (c : Case) (n : Count) :
    (candidates s c n).map Prod.fst = grounds s := by
  have stable : ∀ xs : List Ground,
      (xs.flatMap fun g =>
        (ending (base s g) c n).map fun u => (g,base s g,u)).map Prod.fst = xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons g gs ih => simp only [List.flatMap_cons,once _ c n (basis s g),List.map_append,
        List.map_cons,List.map_nil,List.cons_append,List.nil_append,ih]
  exact stable _

/-- Deliberately synthetic terminal evidence for testing two explanations
of a single ṅīp, before any prohibitions. -/
theorem coincident :
    candidates {word := "bharan", terminal := [⟨.affix,['u']⟩]} .instr .du =
      [(.ending,⟨"bharan",.ngip⟩,"bhyām"),(.marked,⟨"bharan",.ngip⟩,"bhyām")] ∧
    candidates {word := "aja"} .abl .du = [(.aOrList,⟨"aja",.tap⟩,"bhyām")] ∧
    candidates {word := "aja",basis := .tap} .dat .du = [] ∧
    ending ⟨"ajā",.other⟩ .dat .du = [] := by
  decide +kernel

end Panini.Whole.Striya
