import Panini.ScopeAudit

/-! The exact height of the recorded inheritance graph. -/

namespace Panini.Inheritance
open Scope ScopeData

theorem certified : Certified table depth := by
  intro i hi
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (every_spec _ audited i hi)).1).1

theorem bounds {i : Nat} (h : i < 3983) :
    depth i ≤ 21 ∧ (depth i = 21 ↔ i ∈ peaks) := by
  have hx := every_spec _ audited i h
  simp only [attest, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hx
  have eq := Bool.eq_iff_iff.mp hx.2
  rw [beq_iff_eq, List.contains_iff_mem] at eq
  exact ⟨hx.1.2, eq⟩

/-- The claimed number of steps is achievable from each individual
reference and no chain from that reference is longer. -/
-- connects: Panini.ScopeData | Panini.Catalog | exact_depth | The certified numerical graph yields an exact chain height for every reference in the working catalog.
theorem exact_depth (r : Catalog.Ref) (h : Catalog.valid r) :
    Chain table (Catalog.ordinal r) (depth (Catalog.ordinal r)) ∧
      ∀ k, Chain table (Catalog.ordinal r) k → k ≤ depth (Catalog.ordinal r) :=
  maximum certified (Catalog.ordinal_spec h).1

theorem upper_bound {i k : Nat} (h : Chain table i k) : k ≤ 21 := by
  have hi : i < 3983 := by cases h <;> assumption
  exact Nat.le_trans (upper certified h) (bounds hi).1

theorem peak_iff {i : Nat} (hi : i < 3983) :
    Chain table i 21 ↔ i ∈ peaks := by
  constructor
  · intro h
    exact (bounds hi).2.mp (Nat.le_antisymm (bounds hi).1 (upper certified h))
  · intro h
    rw [← (bounds hi).2.mpr h]
    exact attain certified hi

def starts : List Catalog.Ref := [⟨6,4,117⟩, ⟨6,4,118⟩, ⟨7,3,115⟩]

theorem peak_names : peaks.map Catalog.atOrdinal = starts := by decide +kernel

-- connects: Panini.ScopeData | Panini.Catalog | longest_iff | The three named references are exactly the possible starts of a 21-step strict chain.
theorem longest_iff {r : Catalog.Ref} (h : Catalog.valid r) :
    Chain table (Catalog.ordinal r) 21 ↔ r ∈ starts := by
  obtain ⟨hi, hr⟩ := Catalog.ordinal_spec h
  rw [peak_iff hi, ← peak_names, List.mem_map]
  constructor
  · exact fun he => ⟨_, he, hr⟩
  · rintro ⟨i, hm, rfl⟩
    have hb : ∀ n ∈ peaks, n < 3983 := by decide
    rwa [(Catalog.atOrdinal_spec (hb i hm)).2]

theorem exact_maximum : (∃ i, Chain table i 21) ∧ ∀ i k, Chain table i k → k ≤ 21 :=
  ⟨⟨3117, (peak_iff (by decide)).mpr (by decide)⟩, fun _ _ => upper_bound⟩

theorem no_unending_chain (f : Nat → Nat) (h : f 0 < 3983) :
    ¬ ∀ n, f (n+1) ∈ sources (f n) (table (f n)) := no_infinite certified f h

-- connects: Panini.ScopeData | Panini.Catalog | address | Every strict source can be decoded in the same catalog and strictly precedes the receiving reference.
theorem address {r : Catalog.Ref} (h : Catalog.valid r) {j : Nat}
    (hj : j ∈ sources (Catalog.ordinal r) (table (Catalog.ordinal r))) :
    Catalog.valid (Catalog.atOrdinal j) ∧ Catalog.ordinal (Catalog.atOrdinal j) = j ∧
      j < Catalog.ordinal r := resolvable certified h hj

end Panini.Inheritance
