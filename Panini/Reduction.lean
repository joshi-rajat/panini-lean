import Panini.ReductionTheory
import Panini.ReductionAudit

/-! ## Relating a compressed index to the existing reading list -/

namespace Panini.Reduction
open ReadingList

theorem route_iff (i j : Nat) : Path earlier i j ↔ ∃ n, Route i j n := by
  constructor
  · intro path
    have go {a b : Nat} (p : Path earlier a b) {n : Nat} (r : Route i a n) :
        ∃ m, Route i b m := by
      induction p generalizing n with
      | here => exact ⟨n,r⟩
      | next e _ ih => exact ih (.next r e)
    exact go path (.start i)
  · rintro ⟨_,p⟩
    induction p with
    | start => exact .here _
    | next _ e ih => exact ih.trans (.next e (.here _))

theorem lists_iff (g : Graph) :
    Equivalent g ↔ ∀ xs, Inside xs → ∀ j, (∃ i ∈ xs, Path g i j) ↔ j ∈ closure xs := by
  constructor
  · intro e xs inside j
    rw [mem_iff inside]
    constructor
    · rintro ⟨i,hi,path⟩
      exact ⟨_,hi,(route_iff i j).mp ((e i (inside _ hi) j).mp path)⟩
    · rintro ⟨i,hi,route⟩
      exact ⟨_,hi,(e i (inside _ hi) j).mpr ((route_iff i j).mpr route)⟩
  · intro h i hi j
    have good : Inside [i] := by simpa [Inside] using hi
    have single := h [i] good j
    rw [mem_iff good] at single
    simpa only [List.mem_singleton,exists_eq_left, ← route_iff] using single

-- connects: Panini.ReductionAudit | Panini.ReadingList | preserves | Following only the retained links recovers the full reading list, for any collection of valid starting references.
theorem preserves (xs : List Nat) (h : Inside xs) (j : Nat) :
    (∃ i ∈ xs, Path kept i j) ↔ j ∈ closure xs :=
  (lists_iff _).mp (same_paths verified) xs h j

-- connects: Panini.ReductionTheory | Panini.ReductionAudit | minimum | Every reachability-equivalent index needs 3,923 or more links. Every minimizer has exactly the same targets in each row.
theorem minimum :
    size earlier = 20890 ∧ size kept = 3923 ∧ Equivalent kept ∧
    ∀ g, Equivalent g → 3923 ≤ size g ∧ (size g = 3923 →
      ∀ i, i < 3983 → ∀ j, j ∈ g i ↔ j ∈ kept i) := by
  refine ⟨totals.1,totals.2,same_paths verified,?_⟩
  intro g same
  obtain ⟨le,eq⟩ := minimal_size verified same
  rw [totals.2] at le eq
  exact ⟨le,fun h => eq h.symm⟩

end Panini.Reduction
