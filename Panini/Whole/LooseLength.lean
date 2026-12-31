import Panini.Whole.LoosePlans

/-!
# Arbitrary extra episodes can be concentrated in the first repeat

This is a choice of witness, not a uniqueness condition. The reader
also accepts expansions shared between several repeated groups.
-/

namespace Panini.Whole.Loose
open Bhuj
open Group (Part part flatten expand)

def Once (ps : List Part) := ∀ p ∈ ps, p.extra = 0

theorem single (p : Part) (ps : List Part) :
    Once (p :: ps) ↔ p.extra = 0 ∧ Once ps := List.forall_mem_cons

theorem single_core (ps : List Part) : Once (core ps) ↔ Once ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change Once (trim p :: core ps) ↔ _
    rw [single,single,ih]
    apply and_congr_left
    intro _
    change min p.extra 1 = 0 ↔ p.extra = 0
    omega

theorem short (ps : List Part) (h : Once ps) : core ps = ps :=
  (fixed _).mpr fun p m => Nat.le_trans (Nat.le_of_eq (h p m)) (by decide)

theorem length (p : Part) (ps : List Part) :
    (flatten (p :: ps)).length = p.extra + 1 + (flatten ps).length := by
  simp only [flatten,List.flatMap_cons,List.length_append,expand,List.length_replicate]

theorem lower (ps : List Part) : (flatten (core ps)).length ≤ (flatten ps).length := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    change (flatten (trim p :: core ps)).length ≤ _
    rw [length,length]
    simp only [trim]
    omega

def enlarge (n : Nat) : List Part → List Part
  | [] => []
  | p :: ps =>
    if p.extra = 0 then p :: enlarge n ps
    else {p with extra := p.extra + n} :: ps

theorem unchanged (n : Nat) (ps : List Part) :
    core (enlarge n ps) = core ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [enlarge]
    split
    · exact congrArg (trim p :: ·) ih
    · rename_i h
      have u : trim {p with extra := p.extra + n} = trim p := by
        simp only [trim,Part.mk.injEq,true_and]
        omega
      exact congrArg (· :: core ps) u

theorem extended (n : Nat) (ps : List Part) (h : ¬Once ps) :
    (flatten (enlarge n ps)).length = (flatten ps).length + n := by
  induction ps with
  | nil => exact (h (by simp [Once])).elim
  | cons p ps ih =>
    rw [enlarge,length]
    split
    · rename_i u
      rw [length,ih (fun q => h ((single ..).mpr ⟨u,q⟩))]
      omega
    · rw [length]
      dsimp only
      omega

def Possible (w : String) (n : Nat) :=
  ∃ ps cs, Letters w ps cs ∧ (flatten ps).length = n

def Productive (w : String) := ∃ ps cs, Letters w ps cs

def Flexible (w : String) := ∃ ps cs, Letters w ps cs ∧ ¬Once ps

theorem counts (w : String) (n : Nat) :
    Possible w n ↔ Productive w ∧ (roots w).length ≤ n ∧
      ((roots w).length = n ∨ Flexible w) := by
  constructor
  · rintro ⟨ps,cs,h,rfl⟩
    refine ⟨⟨_,_,h⟩,by rw [recover_roots h]; exact lower _,?_⟩
    by_cases e : Once ps
    · left
      rw [recover_roots h,short _ e]
    · exact .inr ⟨_,_,h,e⟩
  · rintro ⟨⟨ps,cs,h⟩,k,(rfl|⟨qs,ds,g,r⟩)⟩
    · exact ⟨_,cs,(same (idem ps) _ _).mpr h,congrArg List.length (recover_roots h).symm⟩
    · let d := n - (roots w).length
      have u := (same (idem qs) _ _).mpr g
      refine ⟨_,ds,(same (unchanged d (core qs)) _ _).mpr u,?_⟩
      rw [extended _ _ (fun f => r ((single_core _).mp f)),← recover_roots g]
      exact Nat.add_sub_of_le k

end Panini.Whole.Loose
