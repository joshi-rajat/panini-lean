import Panini.Whole.StackSearch

/-!
# Count the readings without building them

One pair of natural numbers suffices for a suffix. The first is the
number of continuations after a verbal particle. The second counts
the continuations after an interruption. These count distinct
classification sequences. They do not count different proofs of
one designation.
-/

namespace Panini.Whole.Stack
open Batch Certified.Particles
open B017 (Register)

def scan (r : Register) (a : Action) (b : Bool) : List Token → Nat × Nat
  | [] => (1,1)
  | x :: xs =>
    let tail := scan r a b xs
    let yes := if allow a b x true then tail.1 else 0
    let no := if allow a b x false then tail.2 else 0
    (yes + no, if r == .vedic then yes + no else no)

theorem extend_length (v d : Bool) (ts : List (List Bool)) :
    (extend v d ts).length = if d then ts.length else 0 := by
  cases d <;> simp [extend]

theorem scan_eq (r : Register) (a : Action) (b : Bool) (xs : List Token) :
    scan r a b xs =
      ((paths r a b true xs).length,(paths r a b false xs).length) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases r <;> simp [scan,paths_step,extend_length,ih]

def count (r : Register) (a : Action) (b : Bool) (xs : List Token) :=
  if b then (scan r a b xs).1 else (scan r a b xs).2

theorem count_eq (r : Register) (a : Action) (b : Bool) (xs : List Token) :
    count r a b xs = (solve r a b xs).length := by
  cases b <;> simp [count,scan_eq,solve]

theorem exists_iff (r : Register) (a : Action) (b : Bool) (xs : List Token) :
    0 < count r a b xs ↔ ∃ vs, Valid r a b xs vs := by
  rw [count_eq,List.length_pos_iff]
  simp only [← exact]
  exact ⟨List.exists_mem_of_ne_nil _,fun ⟨_,m⟩ h => by rw [h] at m; contradiction⟩

theorem bounds (a : Action) (b : Bool) (xs : List Token) :
    (scan .ordinary a b xs).1 ≤ xs.length + 1 ∧ (scan .ordinary a b xs).2 ≤ 1 := by
  induction xs with
  | nil => simp [scan]
  | cons x xs ih =>
    simp [scan]
    split <;> split <;> omega

theorem ordinary (a : Action) (b : Bool) (xs : List Token) :
    count .ordinary a b xs ≤ if b then xs.length + 1 else 1 := by
  cases b
  · exact (bounds a false xs).2
  · exact (bounds a true xs).1

def optionalCount (a : Action) (b : Bool) (xs : List Token) :=
  (xs.filter (optionalKP a b)).length

theorem flexibility (a : Action) (b : Bool) (x : Token) :
    allow a b x true = true ∨ allow a b x false = true := by
  by_cases h : marked a x = true <;> by_cases g : designates a b x = true <;>
    simp [allow,h,g]

theorem extra (a : Action) (b : Bool) (x : Token) :
    optionalKP a b x = (allow a b x true && allow a b x false) := by
  rw [Bool.eq_iff_iff,option,Bool.and_eq_true,ambivalent]

theorem all_vedic (a : Action) (b : Bool) (xs : List Token) :
    scan .vedic a b xs = (2 ^ optionalCount a b xs,2 ^ optionalCount a b xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := flexibility a b x
    rw [scan,ih]
    cases p : allow a b x true <;> cases q : allow a b x false <;>
      simp [optionalCount,List.filter_cons,extra,p,q,Nat.pow_succ,Nat.mul_two] at h ⊢

theorem vedic_count (a : Action) (b : Bool) (xs : List Token) :
    count .vedic a b xs = 2 ^ optionalCount a b xs := by
  simp [count,all_vedic]


theorem full_stack (a : Action) (xs : List Token) :
    (scan .ordinary a true xs).1 = xs.length + 1 ↔ ∀ x ∈ xs, Choice a true x := by
  induction xs with
  | nil => simp [scan]
  | cons x xs ih =>
    obtain ⟨t,m⟩ := bounds a true xs
    simp only [scan,List.length_cons,List.forall_mem_cons]
    constructor
    · intro h
      rw [← ambivalent,← ih]
      split at h <;> split at h
      · exact ⟨⟨by assumption,by assumption⟩,by omega⟩
      all_goals omega
    · rintro ⟨p,q⟩
      obtain ⟨l,r⟩ := (ambivalent ..).mpr p
      have o : (scan .ordinary a true xs).2 = 1 := by
        clear ih t m
        induction xs with
        | nil => rfl
        | cons y ys it =>
          obtain ⟨u,v⟩ := List.forall_mem_cons.mp q
          simp [scan,((ambivalent ..).mpr u).2,it v]
      simp [l,r,o,ih.mpr q]

end Panini.Whole.Stack
