import Panini.Whole.HiSite

/-!
# Resolve the overlap of dhi and luk proposals

Compare two explicit orders at a common visible stem. The replacement
first policy follows the documented śṛṇu exception at that site.
Results for other simultaneous applications compare the policies
without assigning an independent textual authority to either order.
-/

namespace Panini.Whole.Directive
open Batch Certified.StemElisions

def dropped (s : Site) (v : Bool) (x : B062.Imperative) :=
  if afterU (onU s v x retained) then [Slot.luk,retained] else [.luk]

def resolve (changeFirst : Bool) (s : Site) (v : Bool) (x : B062.Imperative) :=
  if shift s v x && (changeFirst || !lose s v x) then [changed]
  else if lose s v x then dropped s v x
  else [retained]

def Permitted (first : Bool) (s : Site) (v p : Bool) (z : Slot) :=
  (Change s v p ∧ (first = true ∨ ¬Drop s) ∧ z = changed) ∨
  (Drop s ∧ (first = false ∨ ¬Change s v p) ∧
    (z = .luk ∨ (v = true ∧ WeakU s ∧ z = retained))) ∨
  (¬Change s v p ∧ ¬Drop s ∧ z = retained)

theorem dropped_iff (s : Site) (v p : Bool) (z : Slot) :
    z ∈ dropped s v (hi p) ↔ z = .luk ∨ (v = true ∧ WeakU s ∧ z = retained) := by
  rw [dropped]
  split
  · next k =>
    obtain ⟨m,rfl⟩ := (extra_iff ..).mp k
    simp [m]
  · next k =>
    rw [extra_iff] at k
    cases v <;> simp_all

theorem resolve_iff (first : Bool) (s : Site) (v p : Bool) (z : Slot) :
    z ∈ resolve first s v (hi p) ↔ Permitted first s v p z := by
  have b : (lose s v (hi p) = false) ↔ ¬Drop s := by rw [← drop_iff s v (hi p)]; simp
  cases first <;> by_cases a : Change s v p <;> by_cases k : Drop s <;>
    simp [resolve,Permitted,change_iff,drop_iff,b,dropped_iff,a,k]

theorem settles (first : Bool) (s : Site) (v : Bool) (x : B062.Imperative) :
    resolve first s v x ≠ [] := by
  unfold resolve dropped
  repeat' split
  all_goals exact List.cons_ne_nil _ _

theorem overlap (s : Site) (v p : Bool) :
    resolve true s v (hi p) ≠ resolve false s v (hi p) ↔ Change s v p ∧ Drop s := by
  have b : (lose s v (hi p) = false) ↔ ¬Drop s := by rw [← drop_iff s v (hi p)]; simp
  by_cases a : Change s v p <;> by_cases k : Drop s <;>
    simp [resolve,change_iff,drop_iff,b,a,k]
  unfold dropped
  split <;> simp [changed]

def run (first : Bool) (s : Site) (i : Speech) :=
  (forms i).flatMap fun x => (resolve first s i.metrical x).map (x,·)

def Realization (first : Bool) (s : Site) (i : Speech) (x : B062.Imperative) (z : Slot) :=
  Addresses i ∧ (x = hi false ∨ (i.metrical = true ∧ x = hi true)) ∧
    Permitted first s i.metrical x.pit z

-- connects: Panini.Whole.HiSite | Panini.Whole.Directive | run_iff | Follow every permitted marking of the addressed imperative to its eventual visible, replaced or deleted slot under either specified priority.
theorem run_iff (first : Bool) (s : Site) (i : Speech) (x : B062.Imperative) (z : Slot) :
    (x,z) ∈ run first s i ↔ Realization first s i x z := by
  have h : (x,z) ∈ run first s i ↔ x ∈ forms i ∧ z ∈ resolve first s i.metrical x := by
    simp [run,List.mem_flatMap,List.mem_map]
  rw [h,choices,Realization,and_assoc]
  refine and_congr_right fun _ => and_congr_right fun q => ?_
  rcases q with rfl|⟨_,rfl⟩ <;> exact resolve_iff ..

theorem productive (first : Bool) (s : Site) (i : Speech) :
    run first s i ≠ [] ↔ Addresses i := by
  constructor
  · intro h
    obtain ⟨⟨x,z⟩,q⟩ := List.exists_mem_of_ne_nil _ h
    exact ((run_iff ..).mp q).1
  · intro a
    obtain ⟨z,m⟩ := List.exists_mem_of_ne_nil _ (settles first s i.metrical (hi false))
    exact List.ne_nil_of_mem ((run_iff first s i (hi false) z).mpr
      ⟨a,.inl rfl,(resolve_iff ..).mp m⟩)

end Panini.Whole.Directive
