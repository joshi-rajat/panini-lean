import Panini.Whole.CliticGrid

/-!
# Complete ambiguity profiles of the three contexts

Frequency counts are over different surface spellings. Each matching
cell is listed once, including when both alternatives are admitted.
-/

namespace Panini.Whole.Clitic
open Batch Certified SentenceAccent
open B183 (Contour)
open Personal (Cell)

def profile (m : Mode) :=
  ((forms m).map (fun w => (lookup m w).length))

def totals (m : Mode) :=
  let sizes := profile m
  (sizes.count 1,sizes.count 2,sizes.count 3)

def valid (m : Mode) (w : String) :=
  let xs := lookup m w
  decide xs.Nodup && 1 ≤ xs.length && xs.length ≤ 3

theorem all_sizes (m : Mode) :
    (forms m).all (valid m) = true ∧
    totals m = (match m with
      | .fullOnly => (28,4,2)
      | .mandatory => (22,4,4)
      | .optional => (30,6,6)) := by
  cases m <;> decide +kernel

theorem maximum (c : Context) (w : String) :
    (lookup (mode c) w).Nodup ∧ (lookup (mode c) w).length ≤ 3 := by
  by_cases h : w ∈ forms (mode c)
  · have j := List.all_eq_true.mp (all_sizes (mode c)).1 w h
    simp [valid] at j
    exact ⟨j.1.1,j.2⟩
  · have k : lookup (mode c) w = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x j
      exact h ((inventory ..).mpr ⟨_,(lookup_iff ..).mp j⟩)
    simp [k]

end Panini.Whole.Clitic
