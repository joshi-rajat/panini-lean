import Panini.Catalog

/-!
# Chains of inherited material in a numbered edition

The input has one row per sūtra. The two lists store zero-based source
ordinals for the fields `an` (carried material) and `ad` (scope). Repeated
sources can contribute several pieces of text. A scope attribution to
the current row is retained in the data. It is not a step to another rule.
The implementation of the data table and its rank certificate are separate
from the theorems here. No claim is made about unrecorded dependencies,
the validity of the editorial choices, or the order of rule application.
-/

namespace Panini.Scope

structure Row where
  carried : List Nat
  scope : List Nat
  deriving Repr, DecidableEq, Inhabited

abbrev Table := Nat → Row

def unique : List Nat → List Nat
  | [] => []
  | i :: xs => if xs.contains i then unique xs else i :: unique xs

theorem mem_unique (xs : List Nat) (j : Nat) : j ∈ unique xs ↔ j ∈ xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [unique]
    split
    · rename_i h
      simp only [ih, List.mem_cons]
      exact ⟨Or.inr, fun h' => h'.elim (fun he => he.symm ▸ List.contains_iff_mem.mp h) id⟩
    · simp [ih]

theorem unique_nodup (xs : List Nat) : (unique xs).Nodup := by
  induction xs with
  | nil => simp [unique]
  | cons i xs ih =>
    rw [unique]
    split
    · exact ih
    · rename_i h
      exact List.nodup_cons.mpr ⟨fun hm => h (List.contains_iff_mem.mpr ((mem_unique _ _).mp hm)), ih⟩

def sources (i : Nat) (row : Row) : List Nat :=
  unique ((row.carried ++ row.scope).filter (· != i))

theorem mem_sources (row : Row) (i j : Nat) :
    j ∈ sources i row ↔ (j ∈ row.carried ∨ j ∈ row.scope) ∧ j ≠ i := by
  rw [sources, mem_unique, List.mem_filter, List.mem_append]
  simp

/-- The local certificate has two independent parts. Check the actual
direction of every source, then verify both sides of the longest-chain
recurrence. A maximum must be attained whenever the claimed rank is positive. -/
def checked (level : Nat → Nat) (i : Nat) (row : Row) : Bool :=
  let parents := sources i row
  row.carried.all (· < i) && row.scope.all (· ≤ i) &&
    parents.all (fun j => level j < level i) &&
    (level i == 0 || parents.any (fun j => level i == level j + 1))

def Certified (t : Table) (level : Nat → Nat) : Prop :=
  ∀ i, i < 3983 → checked level i (t i) = true

theorem criteria (level : Nat → Nat) (i : Nat) (r : Row) :
    checked level i r = true ↔
      ((∀ j ∈ r.carried, j < i) ∧ (∀ j ∈ r.scope, j ≤ i)) ∧
      (∀ j ∈ sources i r, level j < level i) ∧
      (level i = 0 ∨ ∃ j ∈ sources i r, level i = level j + 1) := by
  simp [checked, List.all_eq_true, List.any_eq_true, and_assoc]

variable {t : Table} {level : Nat → Nat} {i j k : Nat}

/-- A chain can stop at any node. Its length counts strict links. -/
inductive Chain (t : Table) : Nat → Nat → Prop where
  | stop {i} : i < 3983 → Chain t i 0
  | step {i j k} : i < 3983 → j ∈ sources i (t i) → Chain t j k → Chain t i (k+1)

theorem backward (h : Certified t level) (hi : i < 3983) (hj : j ∈ sources i (t i)) :
    j < i ∧ level j < level i := by
  have hh := (criteria _ _ _).mp (h i hi)
  refine ⟨?_, hh.2.1 j hj⟩
  obtain ⟨hc | hs, ne⟩ := (mem_sources _ _ _).mp hj
  · exact hh.1.1 _ hc
  · exact Nat.lt_of_le_of_ne (hh.1.2 _ hs) ne

theorem upper (h : Certified t level) (hc : Chain t i k) : k ≤ level i := by
  induction hc with
  | stop _ => exact Nat.zero_le _
  | step hi hj _ ih => exact Nat.lt_of_le_of_lt ih (backward h hi hj).2

theorem attain (h : Certified t level) (hi : i < 3983) : Chain t i (level i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    obtain hz | ⟨j, hj, he⟩ := ((criteria _ _ _).mp (h i hi)).2.2
    · rw [hz]
      exact .stop hi
    · have smaller := (backward h hi hj).1
      rw [he]
      exact .step hi hj (ih j smaller (Nat.lt_trans smaller hi))

/-- Every valid start has the claimed maximum, even when several choices tie. -/
theorem maximum (h : Certified t level) (hi : i < 3983) :
    Chain t i (level i) ∧ ∀ n, Chain t i n → n ≤ level i :=
  ⟨attain h hi, fun _ => upper h⟩

theorem no_infinite (h : Certified t level) (f : Nat → Nat) (hi : f 0 < 3983) :
    ¬ ∀ n, f (n+1) ∈ sources (f n) (t (f n)) := by
  intro paths
  have aux (n : Nat) : f n < 3983 ∧ level (f n) + n ≤ level (f 0) := by
    induction n with
    | zero => exact ⟨hi, by simp⟩
    | succ n ih =>
      obtain ⟨_, _⟩ := backward h ih.1 (paths n)
      omega
  have hx := aux (level (f 0) + 1)
  omega

/-- Strict references can be printed in the verified catalog. -/
theorem resolvable (h : Certified t level) {r : Catalog.Ref} (hr : Catalog.valid r)
    (hj : j ∈ sources (Catalog.ordinal r) (t (Catalog.ordinal r))) :
    Catalog.valid (Catalog.atOrdinal j) ∧
    Catalog.ordinal (Catalog.atOrdinal j) = j ∧ j < Catalog.ordinal r := by
  have hi := (Catalog.ordinal_spec hr).1
  have lt := (backward h hi hj).1
  exact ⟨(Catalog.atOrdinal_spec (Nat.lt_trans lt hi)).1,
         (Catalog.atOrdinal_spec (Nat.lt_trans lt hi)).2, lt⟩

end Panini.Scope
