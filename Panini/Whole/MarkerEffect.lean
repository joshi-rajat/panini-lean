import Panini.Whole.HiChoice

/-!
# When does a difference at the marker stage matter?

Vary the pit marking at the same supplied stem boundary. Distinguish
a difference of immediate slot lists from a difference of finished
words. Later operations could still distinguish two equal slots.
-/

namespace Panini.Whole.Directive
open Batch Certified.StemElisions

theorem list_forms {i : Speech} (a : Addresses i) :
    forms i = if i.metrical then [hi false,hi true] else [hi false] := by
  rw [forms,if_pos ((asks ..).mpr a)]
  cases v : i.metrical <;> simp only [actions,cell,v] <;> rfl

theorem same_loss (s : Site) (v p : Bool) :
    dropped s v (hi p) = (if v then if afterU (onU s true (hi false) retained)
      then [Slot.luk,retained] else [.luk] else [.luk]) := by
  have e : afterU (onU s v (hi p) retained) = afterU (onU s v (hi false) retained) :=
    Bool.eq_iff_iff.mpr ((extra_iff ..).trans (extra_iff ..).symm)
  unfold dropped
  rw [e]
  cases v
  · simp [extra_iff]
  · rfl

theorem different (s : Site) (first : Bool) :
    resolve first s true (hi true) ≠ resolve first s true (hi false) ↔
      ¬RegularChange s ∧ ¬Listed s ∧ (first = true ∨ ¬Drop s) := by
  have b (p : Bool) : lose s true (hi p) = false ↔ ¬Drop s :=
    by rw [← drop_iff s true (hi p)]; simp
  cases first <;> by_cases d : Drop s <;> by_cases h : RegularChange s <;>
    by_cases l : Listed s <;>
    simp [resolve,change_iff,Change,drop_iff,b,same_loss,d,h,l,changed,retained]
  all_goals split <;> simp

-- connects: Panini.Whole.HiChoice | Panini.Whole.HiMarks | exposes | Detect exactly when the metrical alternative alters the available slots at the same supplied stem.
theorem exposes {i : Speech} (a : Addresses i) (s : Site) (first : Bool) :
    (∃ x y z, (x,z) ∈ run first s i ∧ y ∈ forms i ∧ z ∉ resolve first s i.metrical y) ↔
      i.metrical = true ∧ ¬RegularChange s ∧ ¬Listed s ∧ (first = true ∨ ¬Drop s) := by
  have m (x z) : (x,z) ∈ run first s i ↔
      x ∈ forms i ∧ z ∈ resolve first s i.metrical x := by
    simp [run,List.mem_flatMap,List.mem_map]
  simp only [m,list_forms a]
  cases v : i.metrical
  · simp
    exact fun _ _ _ e h g => by subst_vars; assumption
  · simp only [if_true,true_and]
    rw [← different]
    constructor
    · rintro ⟨x,y,z,⟨p,q⟩,k,h⟩ eq
      simp at p k
      rcases p with rfl|rfl <;> rcases k with rfl|rfl <;> simp_all
    · intro ne
      have d := (different ..).mp ne
      refine ⟨hi true,hi false,changed,⟨by simp,?_⟩,by simp,?_⟩
      · rw [resolve_iff]
        exact .inl ⟨.inr (.inr ⟨rfl,rfl⟩),d.2.2,rfl⟩
      · rw [resolve_iff]
        simp [Permitted,Change,d.1,d.2.1,changed,retained]

def listen : Site := ⟨.srnu,"SfR".data,'u',.otherAffix⟩

theorem srnu (p : Bool) :
    resolve true listen true (hi p) = [changed] ∧
    resolve false listen true (hi p) = [.luk,retained] ∧
    resolve true listen false (hi false) = [.luk] := by
  cases p <;> decide +kernel

end Panini.Whole.Directive
