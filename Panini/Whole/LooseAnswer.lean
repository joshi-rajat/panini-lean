import Panini.Whole.LooseRange

/-!
# A finite answer for all compatible episode counts

Empty for invalid input, a singleton for an alternating sequence,
and a closed lower bound with no upper bound otherwise.
-/

namespace Panini.Whole.Loose
open Bhuj
open Group (Part part flatten)

inductive Range where
  | empty
  | single (n : Nat)
  | fromN (n : Nat)
  deriving DecidableEq, Repr

def Range.contains : Range → Nat → Bool
  | .empty,_ => false
  | .single n,i => n == i
  | .fromN n,i => decide (n ≤ i)

def alternating : List Act → Bool
  | a :: b :: l => decide (a ≠ b) && alternating (b :: l)
  | _ => true

theorem alternating_iff (l : List Act) :
    alternating l = true ↔ Group.Alternating l := by
  induction l using Group.split.induct with
  | case1 | case2 => exact iff_of_true rfl trivial
  | case3 a b l ih _ => rw [alternating,Group.Alternating,Bool.and_eq_true,decide_eq_true_eq,ih]

theorem productive (w : String) : Productive w ↔ plans w ≠ [] := by
  constructor
  · rintro ⟨ps,cs,h⟩ e
    have m := (exact ..).mpr h
    rw [e] at m
    contradiction
  · intro h
    cases e : plans w with
    | nil => exact (h e).elim
    | cons p l =>
      obtain ⟨ps,cs⟩ := p
      exact ⟨_,_,((members w ps cs).mp (by rw [e]; exact .head _)).2⟩

def answer (w : String) : Range :=
  if (plans w).isEmpty then .empty
  else if alternating (roots w) then .single (roots w).length
  else .fromN (roots w).length

theorem answer_iff (w : String) (n : Nat) :
    (answer w).contains n = true ↔ Possible w n := by
  rw [possibilities,productive,← alternating_iff,answer]
  by_cases e : plans w = []
  · simp [e,Range.contains]
  · have m : (plans w).isEmpty = false := List.isEmpty_eq_false_iff.mpr e
    cases j : alternating (roots w) <;> simp [m,e,Range.contains] <;> omega

theorem counts_episodes (w : String) (n : Nat) :
    (answer w).contains n = true ↔
      ∃ r : Scene, w ∈ grammar.outputs r ∧ (Group.heard r.blocks).length = n := by
  rw [answer_iff]
  constructor
  · rintro ⟨ps,cs,⟨r,rfl,m⟩,rfl⟩
    have h := (Bhuj.exact ..).mp m
    exact ⟨r,(outputs ..).mpr ⟨_,h⟩,congrArg List.length (Group.forget (safe ((normal ..).mp h).1))⟩
  · rintro ⟨r,v,rfl⟩
    obtain ⟨cs,h⟩ := (outputs ..).mp v
    exact ⟨_,cs,⟨r,rfl,(Bhuj.exact ..).mpr h⟩,
      congrArg List.length (Group.forget (safe ((normal ..).mp h).1)).symm⟩

end Panini.Whole.Loose
