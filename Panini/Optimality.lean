import Panini.Minimum
import Panini.Distinct
import Panini.Markers

/-!
# Minimizing sound positions first, then endpoints

The assertions quantify over arbitrary finite competing lists. Only the
target sets are fixed. In particular, an alternative need not place a
marker after the same sound as in the traditional table.
-/

namespace Panini

def Represents (xs : List Sound) (marks : List Nat) : Prop :=
  ∀ c ∈ inventory, Marked xs marks (denote c)

theorem Represents.realizes {xs : List Sound} {marks : List Nat}
    (ok : Represents xs marks) : Realizes xs := by
  intro c hc
  obtain ⟨lo, hi, _, spec⟩ := ok c hc
  exact ⟨lo, hi, spec⟩

theorem traditional_represents : Represents sounds ends := by
  intro c hc
  exact ⟨sounds.idxOf c.1, rowEnd c.2, (inventory_valid c hc).1,
    fun _ => mem_decode_iff⟩

theorem ends_length : ends.length = 14 := by decide
theorem ends_nodup : ends.Nodup := by decide

/-- Minimize the number of sound slots, then the number of closing positions. -/
theorem lexicographic_minimum {xs : List Sound} {marks : List Nat}
    (ok : Represents xs marks) :
    43 ≤ xs.length ∧ (xs.length = 43 → 14 ≤ marks.length) := by
  refine ⟨minimum_length ok.realizes, fun eq => ?_⟩
  exact markers_lower_bound (optimal_repeats_only_h ok.realizes (Nat.le_of_eq eq))
    (covers_sounds ok.realizes) ok

end Panini
