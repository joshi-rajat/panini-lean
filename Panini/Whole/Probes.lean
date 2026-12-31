import Panini.Whole.FastGrouping
import Panini.Whole.NestedExample

/-!
# Cost of reconstructing one candidate

Count only the tests of a proposed dependent-governor pair. Looking
inside a reading is itself a list search. The cost of validating all
spans, deduplication and the size of semantic inputs are separate.
-/

namespace Panini.Whole.Nested
open Certified.CompoundScope

def probes (p : Probe) (t : Tree) : Forest → Nat
  | [] => 0
  | a :: st =>
    if p a.head.id t.head.id then 1 + probes p (.node a t) st
    else 1

theorem cost (p : Probe) (t : Tree) (st : Forest) :
    probes p t st + (collapse p t st).length ≤ st.length + 2 := by
  induction st generalizing t with
  | nil => simp [probes,collapse]
  | cons a ls ih =>
    rw [probes,collapse]
    split
    · have h := ih (.node a t)
      rw [List.length_cons]
      omega
    · simp
      omega

def tests (p : Probe) (st : Forest) : List Token → Nat
  | [] => 0
  | v :: xs => probes p (.leaf v) st + tests p (collapse p (.leaf v) st) xs

theorem accounting (p : Probe) (st : Forest) (xs : List Token) :
    tests p st xs + (feed p st xs).length ≤ 2 * xs.length + st.length := by
  induction xs generalizing st with
  | nil => simp [tests,feed]
  | cons v xs ih =>
    have h := cost p (.leaf v) st
    have k := ih (collapse p (.leaf v) st)
    rw [tests,List.length_cons]
    change _ + (feed p (collapse p (.leaf v) st) xs).length ≤ _
    omega

theorem nonempty (p : Probe) (t : Tree) (st : Forest) : collapse p t st ≠ [] := by
  induction st generalizing t with
  | nil => exact List.cons_ne_nil _ _
  | cons a ls ih =>
    rw [collapse]
    split
    · exact ih _
    · exact List.cons_ne_nil _ _

theorem left_over (p : Probe) (st : Forest) (xs : List Token) (k : st ≠ []) :
    feed p st xs ≠ [] := by
  induction xs generalizing st with
  | nil => exact k
  | cons v xs ih => exact ih _ (nonempty p (.leaf v) st)

theorem linear (p : Probe) (xs : List Token) :
    tests p [] xs ≤ 2 * (xs.length - 1) := by
  cases xs with
  | nil => simp [tests]
  | cons v xs =>
    have h := accounting p [.leaf v] xs
    have k := left_over p [.leaf v] xs (by simp)
    have n := mt List.length_eq_zero_iff.mp k
    simp only [List.length_cons,List.length_nil] at h
    simp only [tests,probes,collapse,List.length_cons,Nat.zero_add]
    omega

open Example in
theorem comparisons :
    fast ambiguous input = [left,right] ∧
    fast narrowed input = [left] ∧ fast repeated input = [left] ∧
    fast splitMeaning input = [] ∧ fast inconsistent input = [] ∧ fast missing input = [] ∧
    fast ambiguous differentUnit = [] ∧
    tests (probe path) [] input = 2 ∧ tests (probe star) [] input = 3 := by
  decide +kernel

end Panini.Whole.Nested
