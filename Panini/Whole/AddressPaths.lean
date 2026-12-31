import Panini.Whole.AddressView
import Panini.Whole.StackCount

/-!
# Enumerating views of a same-sentence context

The reference relation retains the actual lists on both sides of the
position under consideration. A single bit suffices to test legality.
The output retains one decision per input word, including identical
tokens. The list is in order from nearest to farthest.
-/

namespace Panini.Whole.Calls
open Batch Certified SentenceAccent Repetition.Finite

def words (xs : List Prior) := xs.map (·.description.word)

def keep (x : Prior) (v : Bool) := if v then [x.description.word] else []

def effective : List Prior → List Bool → List Word
  | x :: xs,v :: vs => keep x v ++ effective xs vs
  | _,_ => []

def Valid (t : Description) : List Word → List Prior → List Bool → Prop
  | _,[],[] => True
  | m,x :: xs,v :: vs =>
    viewOf (make x t m (words xs) v) = true ∧ Valid t (m ++ keep x v) xs vs
  | _,_,_ => False

/-- Representatives of the two equivalence classes of nearer lists. -/
def test (x : Prior) (t : Description) (e v : Bool) :=
  viewOf (make x t (if e then [] else [t.word]) [] v)

theorem test_iff (x : Prior) (t : Description) (e v : Bool) :
    test x t e v = true ↔ Licensed x t e v := by
  rw [test,view]
  cases e <;> rfl

theorem invariant (x : Prior) (t : Description) (m f : List Word) (v : Bool) :
    test x t m.isEmpty v = true ↔ viewOf (make x t m f v) = true := by
  rw [test_iff,view]

def paths (t : Description) : Bool → List Prior → List (List Bool)
  | _,[] => [[]]
  | e,x :: xs =>
    (if test x t e true then (paths t false xs).map (true :: ·) else []) ++
    (if test x t e false then (paths t e xs).map (false :: ·) else [])

theorem step (t : Description) (e : Bool) (x : Prior) (xs : List Prior) :
    paths t e (x :: xs) =
      Stack.extend true (test x t e true) (paths t false xs) ++
      Stack.extend false (test x t e false) (paths t e xs) := by rw [paths]; rfl

theorem unique (t : Description) (e : Bool) (xs : List Prior) :
    (paths t e xs).Nodup := by
  induction xs generalizing e with
  | nil => simp [paths]
  | cons x xs ih =>
    rw [step]
    exact Stack.disjoint _ _ (ih false) (ih e)

-- connects: Panini.Whole.AddressView | Panini.Whole.StackSearch | exhaustive | Enumerate all visibility histories against the three full-context tests.
theorem exhaustive (t : Description) (m : List Word) (xs : List Prior) (vs : List Bool) :
    vs ∈ paths t m.isEmpty xs ↔ Valid t m xs vs := by
  induction xs generalizing m vs with
  | nil => cases vs <;> simp [paths,Valid]
  | cons x xs ih =>
    cases vs with
    | nil => simp [step,Stack.extended,Valid]
    | cons v vs =>
      have z : (m ++ [x.description.word]).isEmpty = false := by cases m <;> rfl
      cases v <;>
        simp [step,Stack.extended,Valid,← ih,← invariant,keep,z]

theorem aligned {t : Description} {m : List Word} {xs : List Prior} {vs : List Bool}
    (a : Valid t m xs vs) : vs.length = xs.length ∧
    (effective xs vs).length = vs.count true := by
  induction xs generalizing m vs with
  | nil => cases vs <;> simp_all [Valid,effective]
  | cons x xs ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      rw [Valid] at a
      obtain ⟨j,k⟩ := ih a.2
      cases v <;> simp [effective,keep,j,k,List.count_cons,Nat.add_comm]


theorem alternatives (x : Prior) (t : Description) (e : Bool) :
    (test x t e true = true ∨ test x t e false = true) ∧
    (test x t e true = true ∧ test x t e false = true ↔
      e = true ∧ Relevant x ∧ General x t ∧ x.description.word.number = .plural) := by
  simp only [test_iff]
  by_cases a : Relevant x
  · by_cases b : e = true ∧ General x t
    · simp [Licensed,a,b]
    · simp [Licensed,a,b,← and_assoc]
  · simp [Licensed,a]

theorem fixed (t : Description) (xs : List Prior) : (paths t false xs).length = 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have q := alternatives x t false
    rw [step,List.length_append,Stack.extend_length,Stack.extend_length,ih]
    cases a : test x t false true <;> cases b : test x t false false <;> simp_all

/-- Only the optional decisions before the first mandatory survivor matter. -/
def opportunities (t : Description) : List Prior → Nat
  | [] => 0
  | x :: xs =>
    if test x t true false then
      opportunities t xs + (if test x t true true then 1 else 0)
    else 0

theorem count (t : Description) (xs : List Prior) :
    (paths t true xs).length = opportunities t xs + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := (alternatives x t true).1
    rw [step,List.length_append,Stack.extend_length,Stack.extend_length,fixed,ih,opportunities]
    cases a : test x t true true <;> cases b : test x t true false <;>
      simp [a,b] at h ⊢ <;> omega

theorem progress (t : Description) (xs : List Prior) :
    ∃ vs, Valid t [] xs vs := by
  have p : (paths t true xs).length > 0 := by rw [count]; omega
  obtain ⟨vs,h⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos p)
  exact ⟨vs,(exhaustive t [] xs vs).mp h⟩

def Optional (t : Description) (x : Prior) :=
  Relevant x ∧ General x t ∧ x.description.word.number = .plural

theorem bound (t : Description) (xs : List Prior) :
    (paths t true xs).length ≤ xs.length + 1 ∧
    ((paths t true xs).length = xs.length + 1 ↔ ∀ x ∈ xs, Optional t x) := by
  simp only [count,Nat.add_le_add_iff_right,Nat.add_right_cancel_iff]
  induction xs with
  | nil => simp [opportunities]
  | cons x xs ih =>
    have g : Optional t x ↔ test x t true true = true ∧ test x t true false = true := by
      simp [Optional,(alternatives x t true).2]
    rw [opportunities,List.length_cons,List.forall_mem_cons,g,← ih.2]
    cases a : test x t true true <;> cases b : test x t true false <;>
      simp <;> omega

end Panini.Whole.Calls
