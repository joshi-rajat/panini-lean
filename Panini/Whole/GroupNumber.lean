import Panini.Whole.GroupSplit

/-!
# A count with two adjacent values instead of an exponential list
-/

namespace Panini.Whole.Group
open Bhuj

theorem prepend_unique (a : Act) (n : Nat) {l : List (List Part)} (h : l.Nodup) :
    (l.map fun ps => Part.mk a n :: ps).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  exact h.imp (fun k r => k (List.cons.inj r).2)

theorem distinct (as : List Act) : (split as).Nodup := by
  induction as using split.induct with
  | case1 => simp [split]
  | case2 a => simp [split]
  | case3 a b l ih jh =>
    rw [split]
    split
    · rw [List.Nodup,List.pairwise_append]
      refine ⟨prepend_unique a 0 ih,prepend_unique a 1 jh,?_⟩
      intro p m q k h
      obtain ⟨xs,_,rfl⟩ := List.mem_map.mp m
      obtain ⟨ys,_,rfl⟩ := List.mem_map.mp k
      simp [one,two] at h
    · rw [List.append_nil]
      exact prepend_unique a 0 ih

def counts : List Act → Nat × Nat
  | [] | [_] => (1,1)
  | a :: b :: l =>
    let z := counts (b :: l)
    (if a = b then z.1 + z.2 else z.1,z.1)

theorem widths (as : List Act) :
    counts as = ((split as).length,(split as.tail).length) := by
  induction as using split.induct with
  | case1 => rfl
  | case2 a => rfl
  | case3 a b l ih _ =>
    rw [counts,ih,split]
    split <;> simp

def ways (as : List Act) := (counts as).1

theorem number (as : List Act) :
    (∀ ps, ps ∈ split as ↔ Fits as ps (heardText as)) ∧
    (split as).Nodup ∧ (split as).length = ways as := by
  exact ⟨exact as,distinct _,congrArg Prod.fst (widths _).symm⟩

theorem step (a b : Act) (l : List Act) :
    ways (a :: b :: l) = ways (b :: l) + if a = b then ways l else 0 := by
  have f (as : List Act) := (number as).2.2
  simp only [← f,split]
  split <;> simp

theorem positive (as : List Act) : 0 < ways as := by
  induction as using split.induct with
  | case1 => exact Nat.zero_lt_one
  | case2 _ => exact Nat.zero_lt_one
  | case3 a b l ih _ => rw [step]; omega

end Panini.Whole.Group
