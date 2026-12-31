import Panini.Whole.GroupWitness

/-!
# Enumerating the groupings

A candidate can take one episode, or take two agreeing adjacent
episodes. Those branches are disjoint because the first part
records how many additional episodes it consumes.
-/

namespace Panini.Whole.Group
open Bhuj

def one (a : Act) (ps : List Part) := Part.mk a 0 :: ps
def two (a : Act) (ps : List Part) := Part.mk a 1 :: ps

def split : List Act → List (List Part)
  | [] => [[]]
  | [a] => [[⟨a,0⟩]]
  | a :: b :: as =>
    (split (b :: as)).map (one a) ++
      (if a = b then (split as).map (two a) else [])

theorem empty (ps : List Part) :
    flatten ps = [] ∧ Short ps ↔ ps = [] := by
  cases ps <;> simp [flatten,Short,expand,List.replicate_succ]

theorem singleton (a : Act) (ps : List Part) :
    flatten ps = [a] ∧ Short ps ↔ ps = [⟨a,0⟩] := by
  cases ps with
  | nil => simp [flatten]
  | cons p l =>
    obtain ⟨x,n⟩ := p
    cases n with
    | zero =>
      change (x :: flatten l = [a] ∧ _) ↔ _
      have h : Short (⟨x,0⟩ :: l) ↔ Short l := by simp [Short]
      rw [h,List.cons.injEq,and_assoc,empty]
      simp
    | succ m =>
      simp [flatten,expand,List.replicate_succ]

theorem branches (a b : Act) (as : List Act) (ps : List Part) :
    (flatten ps = a :: b :: as ∧ Short ps) ↔
    (∃ l, (flatten l = b :: as ∧ Short l) ∧ one a l = ps) ∨
    (a = b ∧ ∃ l, (flatten l = as ∧ Short l) ∧ two a l = ps) := by
  constructor
  · rintro ⟨e,v⟩
    cases ps with
    | nil => contradiction
    | cons p l =>
      obtain ⟨x,i⟩ := p
      have u : i ≤ 1 := v _ (.head _)
      have r : Short l := fun p g => v p (.tail _ g)
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · change x :: flatten l = _ at e
        obtain ⟨rfl,w⟩ := List.cons.inj e
        exact .inl ⟨l,⟨w,r⟩,rfl⟩
      · change x :: x :: flatten l = _ at e
        obtain ⟨rfl,w⟩ := List.cons.inj e
        obtain ⟨rfl,z⟩ := List.cons.inj w
        exact .inr ⟨rfl,l,⟨z,r⟩,rfl⟩
  · rintro (⟨l,⟨m,v⟩,rfl⟩ | ⟨rfl,l,⟨m,v⟩,rfl⟩)
    · refine ⟨congrArg (List.cons a) m,?_⟩
      simpa [one,Short] using v
    · refine ⟨congrArg (List.cons a) (congrArg (List.cons a) m),?_⟩
      simpa [two,Short] using v

theorem lists (as : List Act) (ps : List Part) :
    ps ∈ split as ↔ flatten ps = as ∧ Short ps := by
  induction as using split.induct generalizing ps with
  | case1 => simp [split,empty]
  | case2 a => simp [split,singleton]
  | case3 a b l ih jh =>
    rw [split,branches]
    by_cases eq : a = b <;> simp [eq,ih,jh,List.mem_map]

theorem exact (as : List Act) (ps : List Part) :
    ps ∈ split as ↔ Fits as ps (heardText as) :=
  (lists ..).trans (explains ..).symm

end Panini.Whole.Group
