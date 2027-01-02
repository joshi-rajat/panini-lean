import Panini.Whole.DeclWave

/-!
# Save the new label when visiting a participant

The reference visit computes an answer inside the lookup function.
During execution a later query may repeat that work many times.
Evaluate once when constructing the updated assignment.
-/

namespace Panini.Whole.DeclSaved
open Certified.CaseAssignment (Role)
open DeclSettle (Labels objects)
open DeclGround (Facts)
open DeclOrders (Rank)

structure Store where
  initial : Labels
  updates : List (Nat × Option Role)

def lookup (s : Store) : Labels := fun i =>
  match s.updates.find? (fun z => i == z.1) with
  | none => s.initial i
  | some p => p.2

variable (x : Rank) (f : Facts) (a : Nat)

def visit (m : Store) (j : Nat) : Store :=
  let r := DeclCycle.finalRole x f a (objects (lookup m)) j
  {m with updates := (j,r) :: m.updates}

def pass (m : Store) (js : List Nat) := js.foldl (visit x f a) m

theorem same_visit (m : Store) (j : Nat) :
    lookup (visit x f a m j) = DeclSettle.visit x f a (lookup m) j := by
  funext i
  by_cases h : i = j <;> simp [visit,lookup,DeclSettle.visit,h]

theorem same_pass (m : Store) (js : List Nat) :
    lookup (pass x f a m js) = DeclSettle.pass x f a (lookup m) js := by
  induction js generalizing m with
  | nil => rfl
  | cons j js ih =>
    change lookup (pass x f a (visit x f a m j) js) =
      DeclSettle.pass x f a (DeclSettle.visit x f a (lookup m) j) js
    rw [ih,same_visit]

def run (n : Nat) : Nat → Store
  | 0 => ⟨DeclChanges.blank,[]⟩
  | k+1 => pass DeclCoupled.high (DeclWave.line n) 0 (run n k) (DeclWave.order (n+1))

theorem same (n k : Nat) : lookup (run n k) = DeclWave.afterPass n k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [run,same_pass,ih,DeclWave.afterPass]

-- connects: Panini.Whole.DeclWave | Panini.Whole.DeclChanges | sharp | The saved updates terminate at the same first complete pass as the reference semantics.
theorem sharp (n k : Nat) (h : 0 < n) :
    DeclChanges.choose DeclCoupled.high (DeclWave.line n) 0 (lookup (run n k)) = none ↔ n ≤ k := by
  rw [same,DeclChanges.done,DeclWave.sharp n h]

end Panini.Whole.DeclSaved
