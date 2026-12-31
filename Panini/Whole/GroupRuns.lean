import Panini.Whole.GroupReplay

/-!
# Independence at changes of action

A new run cannot pair its first episode with the end of a run
of the other action. Prove multiplicativity even when the lists
on both sides contain further changes of action.
-/

namespace Panini.Whole.Group
open Bhuj

def Break (l r : List Act) :=
  ∀ a b, l.getLast? = some a → r.head? = some b → a ≠ b

theorem separate (l r : List Act) (h : Break l r) :
    ways (l ++ r) = ways l * ways r := by
  induction l using split.induct with
  | case1 => rw [List.nil_append,show ways [] = 1 from rfl,Nat.one_mul]
  | case2 a =>
    cases r with
    | nil => rw [List.append_nil,show ways [] = 1 from rfl,Nat.mul_one]
    | cons b r =>
      have k : a ≠ b := h a b rfl rfl
      rw [List.singleton_append,step,if_neg k,Nat.add_zero,show ways [a] = 1 from rfl,Nat.one_mul]
  | case3 a b l ih jh =>
    have z : Break (b :: l) r := by simpa [Break] using h
    have y : Break l r := by
      cases l with
      | nil => simp [Break]
      | cons => simpa [Break] using z
    rw [List.cons_append,List.cons_append,step,step a b l,Nat.add_mul,
      ← List.cons_append,ih z,jh y]
    split <;> simp

theorem run_length (a : Act) (n : Nat) (r : List Act)
    (h : ∀ b, r.head? = some b → a ≠ b) :
    ways (List.replicate n a ++ r) = fib n * ways r := by
  rw [separate,sharp]
  intro i j e u
  have p := List.mem_of_getLast? e
  rw [List.mem_replicate] at p
  exact p.2.symm ▸ h j u

theorem two_runs (a b : Act) (m n : Nat) (d : a ≠ b) :
    amount (heardText (List.replicate m a ++ List.replicate n b)) = fib m * fib n := by
  rw [amount,from_text]
  change ways (List.replicate m a ++ List.replicate n b) = _
  rw [run_length,sharp]
  intro i h
  cases n with
  | zero => contradiction
  | succ n =>
    rw [List.replicate_succ,List.head?_cons,Option.some.injEq] at h
    exact h ▸ d

end Panini.Whole.Group
