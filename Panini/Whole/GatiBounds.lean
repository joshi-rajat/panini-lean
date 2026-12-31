import Panini.Whole.GatiNames
import Panini.Whole.StackOrder

/-!
# Which lengths of an ordinary verbal stack are possible?

Read the words from the root outwards. The farthest required verbal
particle determines the lower bound, the nearest required interruption
determines the upper bound. These two bounds describe every legal length.
-/

namespace Panini.Whole.Gati
open Batch Certified.Particles

def Fits : List Site → List Bool → Prop
  | [], [] => True
  | x :: xs, v :: vs => Eligible x v ∧ Fits xs vs
  | _, _ => False

theorem lengths {xs : List Site} {vs : List Bool} (h : Fits xs vs) : vs.length = xs.length := by
  induction xs generalizing vs with
  | nil => cases vs <;> simp [Fits] at h ⊢
  | cons x xs ih =>
    cases vs with
    | nil => contradiction
    | cons v vs => simp [ih h.2]

def lower : List Site → Nat
  | [] => 0
  | x :: xs =>
    let k := lower xs
    if k == 0 && checked x xs.length false then 0 else k+1

def upper : List Site → Nat
  | [] => 0
  | x :: xs => if checked x xs.length true then upper xs + 1 else 0

theorem bounds (xs : List Site) : lower xs ≤ xs.length ∧ upper xs ≤ xs.length := by
  induction xs with
  | nil => simp [lower,upper]
  | cons x xs ih =>
    simp only [lower,upper,List.length_cons]
    split <;> split <;> omega

def bits (n k : Nat) := List.replicate k true ++ List.replicate (n-k) false

theorem zero (xs : List Site) : Fits xs (List.replicate xs.length false) ↔ lower xs = 0 := by
  induction xs with
  | nil => simp [Fits,lower]
  | cons x xs ih =>
    simp [List.replicate_succ,Fits,ih,lower,checked_iff,and_comm]

theorem step (x : Site) (xs : List Site) (k : Nat) :
    lower (x :: xs) ≤ k+1 ∧ k+1 ≤ upper (x :: xs) ↔
      Eligible x true ∧ (lower xs ≤ k ∧ k ≤ upper xs) := by
  simp only [lower,upper,Bool.and_eq_true,beq_iff_eq]
  by_cases h : checked x xs.length true = true
  · simp only [h,← checked_iff x xs.length,if_true,true_and]
    split <;> omega
  · simp [h,← checked_iff x xs.length]

theorem fits_iff (xs : List Site) (k : Nat) :
    Fits xs (bits xs.length k) ↔ lower xs ≤ k ∧ k ≤ upper xs := by
  induction xs generalizing k with
  | nil =>
    cases k <;> simp [Fits,bits,lower,upper,List.replicate_succ]
  | cons x xs ih =>
    cases k with
    | zero =>
      rw [show bits (x::xs).length 0 = List.replicate (x::xs).length false by simp [bits],zero]
      omega
    | succ k =>
      rw [step]
      have h : bits (x::xs).length (k+1) = true :: bits xs.length k :=
        by simp [bits,List.replicate_succ]
      rw [h,Fits,ih]

theorem at_most (n k : Nat) (h : k ≤ n) :
    Stack.Ordered true (bits n k) ∧ (bits n k).count true = k := by
  induction k generalizing n with
  | zero =>
    cases n <;> simp [bits,List.replicate_succ,Stack.Ordered,Stack.no_true,List.count_replicate]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have e : bits (n+1) (k+1) = true :: bits n k := by simp [bits,List.replicate_succ]
      simp [e,Stack.Ordered,(ih n (by omega)).1,(ih n (by omega)).2]


theorem constant {vs : List Bool} (h : true ∉ vs) :
    vs = List.replicate vs.length false := by
  apply List.eq_replicate_of_mem
  intro b e
  cases b
  · rfl
  · contradiction

theorem shape {vs : List Bool} (h : Stack.Ordered true vs) :
    vs = bits vs.length (vs.count true) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    cases v
    · have f := (Stack.no_true vs).mp h.2
      have k := List.count_eq_zero_of_not_mem f
      simp only [bits,List.count_cons,List.length_cons,k]
      simp [List.replicate_succ]
      exact constant f
    · have g := ih h.2
      simp [bits,List.replicate_succ] at g ⊢
      exact g

def LegalBits (b : Bool) (xs : List Site) (vs : List Bool) :=
  Fits xs vs ∧ Stack.Spans .ordinary b vs

def sizes (b : Bool) (xs : List Site) :=
  List.range' (lower xs) ((if b then upper xs else 0) + 1 - lower xs)

theorem in_range_iff (b : Bool) (xs : List Site) (k : Nat) :
    k ∈ sizes b xs ↔ lower xs ≤ k ∧ k ≤ upper xs ∧ (b = false → k = 0) := by
  simp only [sizes,List.mem_range',Nat.one_mul]
  cases b <;> simp <;> constructor
  all_goals first
    | rintro ⟨a,h,e⟩; omega
    | intro u; exact ⟨k-lower xs,by omega,by omega⟩

theorem every_length (b : Bool) (xs : List Site) (vs : List Bool) :
    LegalBits b xs vs ↔ ∃ k ∈ sizes b xs, vs = bits xs.length k := by
  constructor
  · rintro ⟨p,m⟩
    have s : Stack.Ordered true vs := by
      cases b
      · have h := (Stack.right vs).mp m
        cases vs with
        | nil => trivial
        | cons v vs =>
          cases v <;> simp [Stack.Ordered,Stack.no_true] at h ⊢
          exact h
      · exact (Stack.ordered_iff ..).mpr m
    have v := shape s
    rw [lengths p] at v
    have h := (fits_iff xs (vs.count true)).mp (v ▸ p)
    refine ⟨vs.count true,(in_range_iff ..).mpr ⟨h.1,h.2,?_⟩,v⟩
    rintro rfl
    exact List.count_eq_zero_of_not_mem ((Stack.right vs).mp m)
  · rintro ⟨k,p,rfl⟩
    obtain ⟨t,u,o⟩ := (in_range_iff ..).mp p
    refine ⟨(fits_iff ..).mpr ⟨t,u⟩,?_⟩
    cases b
    · rw [Stack.right,o rfl]
      simp [bits]
    · exact (Stack.ordered_iff ..).mp (at_most _ _ (Nat.le_trans u (bounds xs).2)).1

end Panini.Whole.Gati
