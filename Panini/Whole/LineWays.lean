import Panini.Whole.LineSchedule

/-!
# Count derivations ending in one fixed spelling

Filtering outcomes retains multiplicities. At each still pending
site exactly one of the children can lead to the requested output,
provided the spelling is attainable at all.
-/

namespace Panini.Whole.Line
open Approach Integration

def ways (s : State) (w : String) :=
  (Engine.outcomes system s).filter (fun t => display t == w)

theorem possible_text (s : State) (w : String) : ways s w ≠ [] ↔ w ∈ texts s := by
  constructor
  · intro h
    obtain ⟨t,k⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨m,e⟩ := List.mem_filter.mp k
    obtain ⟨tr,j⟩ := Engine.mem_outcomes.mp m
    rw [← beq_iff_eq.mp e]
    exact (complete j).2
  · intro h
    obtain ⟨tr,t,k,_,e⟩ := build _ _ _ (List.Perm.refl _) h
    exact List.ne_nil_of_mem (show t ∈ ways s w from List.mem_filter.mpr
      ⟨Engine.mem_outcomes.mpr ⟨tr,Engine.mem_runs.mp k⟩,beq_iff_eq.mpr e⟩)

theorem edit_distinct (s : State) (i : Nat) : (edit s i).Nodup := by
  induction s generalizing i with
  | nil => simp [edit]
  | cons c s ih =>
    cases i with
    | zero =>
      rw [edit]
      split
      · rw [changed]
        apply List.pairwise_map.mpr
        refine (small_unique (size s)).imp ?_
        intro a b ne e
        exact ne (Option.some.inj (congrArg Cell.result (List.cons.inj e).1))
      · simp
    | succ i =>
      rw [edit]
      apply List.pairwise_map.mpr
      exact (ih i).imp fun ne e => ne (List.cons.inj e).2

def children (s : State) (i : Nat) (w : String) :=
  (edit s i).filter fun t => (texts t).contains w

theorem single {s t : State} {w : String} {i : Nat} (k : t ∈ edit s i) (h : w ∈ texts t) :
    children s i w = [t] := by
  refine UniqueRow.singleton ((edit_distinct s i).filter _) ?_
  intro u
  rw [children,List.mem_filter,List.contains_iff_mem]
  exact ⟨fun ⟨p,q⟩ => select p k q h,fun e => e.symm ▸ And.intro k h⟩

theorem remove_dead (xs : List State) (w : String) :
    (xs.flatMap fun t => ways t w) =
    ((xs.filter fun t => (texts t).contains w).flatMap fun t => ways t w) := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    rw [List.flatMap_cons,List.filter_cons,ih]
    split
    · rfl
    · rename_i k
      have e : ways t w = [] :=
        Classical.byContradiction fun h => k (List.contains_iff_mem.mpr ((possible_text ..).mp h))
      rw [e,List.nil_append]

theorem branch {s t : State} {w : String} {i : Nat} (k : t ∈ edit s i) (h : w ∈ texts t) :
    ((edit s i).flatMap fun u => ways u w) = ways t w := by
  rw [remove_dead]
  change (children s i w).flatMap _ = _
  simp [single k h]

end Panini.Whole.Line
