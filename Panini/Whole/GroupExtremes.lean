import Panini.Whole.GroupNumber

/-!
# Extremes among lists of equal length

The upper bound is the Fibonacci sequence starting 1, 1.
The minimum and maximum include the empty and one-episode cases.
-/

namespace Panini.Whole.Group
open Bhuj

def fib : Nat → Nat
  | 0 | 1 => 1
  | n + 2 => fib (n+1) + fib n

theorem nonzero (n : Nat) : 0 < fib n := by
  induction n using fib.induct with
  | case1 | case2 => exact Nat.zero_lt_one
  | case3 n ih _ => rw [fib]; omega

def Alternating : List Act → Prop
  | a :: b :: l => a ≠ b ∧ Alternating (b :: l)
  | _ => True

def Constant : List Act → Prop
  | a :: b :: l => a = b ∧ Constant (b :: l)
  | _ => True

theorem constant_tail (a : Act) (l : List Act) (h : Constant (a :: l)) : Constant l := by
  cases l with
  | nil => trivial
  | cons => exact h.2

theorem minimum (as : List Act) : ways as = 1 ↔ Alternating as := by
  induction as using split.induct with
  | case1 | case2 => exact iff_of_true rfl trivial
  | case3 a b l ih _ =>
    rw [step,Alternating]
    by_cases e : a = b
    · have a₁ := positive (b :: l)
      have a₂ := positive l
      rw [if_pos e]
      exact iff_of_false (by omega) (fun k => k.1 e)
    · rw [if_neg e,Nat.add_zero,and_iff_right e,ih]

theorem maximum (as : List Act) :
    ways as ≤ fib as.length ∧ (ways as = fib as.length ↔ Constant as) := by
  induction as using split.induct with
  | case1 | case2 => exact ⟨Nat.le_refl _,iff_of_true rfl trivial⟩
  | case3 a b l ih jh =>
    rw [step,Constant,List.length_cons,List.length_cons,fib]
    rw [List.length_cons] at ih
    by_cases e : a = b
    · rw [if_pos e,and_iff_right e]
      refine ⟨by omega,?_⟩
      constructor
      · intro h
        exact ih.2.mp (by omega)
      · intro h
        rw [ih.2.mpr h,jh.2.mpr (constant_tail _ _ h)]
    · have u := nonzero l.length
      rw [if_neg e,Nat.add_zero]
      exact ⟨by omega,iff_of_false (by omega) (fun h => e h.1)⟩

theorem sharp (a : Act) (n : Nat) :
    ways (List.replicate n a) = fib n := by
  have k : Constant (List.replicate n a) := by
    induction n with
    | zero => trivial
    | succ n ih =>
      cases n with
      | zero => trivial
      | succ n => exact ⟨rfl,ih⟩
  simpa using (maximum _).2.mpr k

end Panini.Whole.Group
