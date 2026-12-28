import Panini.Inventory

/-!
Check that all 41 inventory entries have distinct extensions. A comparison
of decoded lists alone could be fooled by the order or the second h.
-/

namespace Panini

/-- One Boolean per distinct sound, in the order of its first occurrence. -/
def membershipVector (p : Code) : List Bool :=
  sounds.dropLast.map fun x => decide (x ∈ decode p.1 p.2)

theorem inventory_vectors_nodup : (inventory.map membershipVector).Nodup := by
  decide +kernel

private theorem differing_bit {p q : Code} {xs : List Sound}
    (hne : (xs.map fun x => decide (x ∈ decode p.1 p.2)) ≠
           (xs.map fun x => decide (x ∈ decode q.1 q.2))) :
    ∃ x, ¬(denote p x ↔ denote q x) := by
  induction xs with
  | nil => exact (hne rfl).elim
  | cons x xs ih =>
    by_cases h : x ∈ decode p.1 p.2 ↔ x ∈ decode q.1 q.2
    · apply ih
      intro heq
      exact hne (by rw [List.map_cons, List.map_cons, decide_eq_decide.mpr h, heq])
    · exact ⟨x, h⟩

/-- Each pair of entries has a sound that belongs to exactly one class. -/
theorem inventory_pairwise_distinct :
    inventory.Pairwise (fun p q => ∃ x, ¬(denote p x ↔ denote q x)) := by
  apply List.Pairwise.of_map membershipVector _ inventory_vectors_nodup
  intro p q h
  exact differing_bit (xs := sounds.dropLast) h

theorem inventory_classes_nodup : (inventory.map denote).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  apply inventory_pairwise_distinct.imp
  rintro p q ⟨x, hx⟩ heq
  exact hx (Iff.of_eq (congrFun heq x))

end Panini
