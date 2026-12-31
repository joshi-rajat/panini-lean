import Panini.Batch.B115

/-!
# Linear scans for the time window of bahu

The width and time units are external data. The input list need not be
sorted and several occurrences can have the same time. The comparison
checks every pair, including the earliest and latest even if neither
appears at an endpoint of the list.
-/

namespace Panini.Whole.Repetition
open Batch.B115

def earliest (first : Event) : List Event → Nat
  | [] => first.time
  | x :: xs => min x.time (earliest first xs)

def latest (first : Event) : List Event → Nat
  | [] => first.time
  | x :: xs => max x.time (latest first xs)

theorem lower (first : Event) (xs : List Event) (z : Nat) :
    z ≤ earliest first xs ↔ ∀ y ∈ first :: xs, z ≤ y.time := by
  induction xs with
  | nil => simp [earliest]
  | cons x xs ih => simp [earliest,Nat.le_min,ih,and_left_comm]

theorem upper (first : Event) (xs : List Event) (z : Nat) :
    latest first xs ≤ z ↔ ∀ y ∈ first :: xs, y.time ≤ z := by
  induction xs with
  | nil => simp [latest]
  | cons x xs ih => simp [latest,Nat.max_le,ih,and_left_comm]

def span : List Event → Nat
  | [] => 0
  | first :: xs => latest first xs - earliest first xs

def Near (es : List Event) (k : Nat) :=
  ∀ x ∈ es, ∀ y ∈ es, x.time ≤ y.time + k

theorem span_iff (es : List Event) (k : Nat) : span es ≤ k ↔ Near es k := by
  cases es with
  | nil => simp [Near,span]
  | cons x xs =>
    rw [span,Nat.sub_le_iff_le_add,Nat.add_comm,upper]
    refine forall_congr' fun y => forall_congr' fun _ => ?_
    change y.time ≤ earliest x xs + k ↔ ∀ z ∈ x :: xs, y.time ≤ z.time + k
    simp only [← Nat.sub_le_iff_le_add,lower]

def close (es : List Event) (k : Nat) := decide (span es ≤ k)

theorem equivalent (es : List Event) (k : Nat) :
    close es k = closeWithin es k := by
  rw [Bool.eq_iff_iff,close,decide_eq_true_eq,span_iff,closeWithinIff]
  rfl

end Panini.Whole.Repetition
