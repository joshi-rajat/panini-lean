import Panini.Certified.Repetition

/-!
# Which predecessors count in the accent of a later word?

Each earlier position is interpreted once, from nearest to farthest.
For the test in 8.1.73 this model reads adjacency in the effective
context already obtained. The raw utterance is never changed.
-/

namespace Panini.Whole.Calls
open Batch Certified SentenceAccent Repetition.Finite

structure Prior where
  description : Description
  opening : Opening := .internal

def Relevant (x : Prior) :=
  x.description.word.vocative = true ∧ x.opening = .internal

def General (x : Prior) (t : Description) :=
  t.word.vocative = true ∧ x.description.denotation = t.denotation ∧
  Narrower x.description.restrictions t.restrictions

open Classical in
noncomputable def Licensed (x : Prior) (t : Description) (empty v : Bool) :=
  if Relevant x then
    if empty = true ∧ General x t then
      v = true ∨ x.description.word.number = .plural
    else v = false
  else v = true

def make (x : Prior) (t : Description) (m f : List Word) (v : Bool) : View :=
  ⟨x.description,x.opening,t,m,f,m ++ (if v then x.description.word :: f else f)⟩

theorem visibility (x : Prior) (t : Description) (m f : List Word) (v : Bool) :
    (make x t m f v).proposed = visible (make x t m f v) ↔ v = true := by
  cases v <;> simp [make,visible]

theorem omission (x : Prior) (t : Description) (m f : List Word) (v : Bool) :
    (make x t m f v).proposed = omitted (make x t m f v) ↔ v = false := by
  cases v <;> simp [make,omitted]


theorem view (x : Prior) (t : Description) (m f : List Word) (v : Bool) :
    viewOf (make x t m f v) = true ↔ Licensed x t m.isEmpty v := by
  have e : earlier (make x t m f v) = true ↔ Relevant x := by
    simp [earlier,make,Relevant]
  have y : Distinguishes (make x t m f v) ↔ Relevant x ∧ m = [] ∧ General x t := Iff.rfl
  have d := (distinguishes_iff _).trans y
  have z : Earlier (make x t m f v) ↔ Relevant x := Iff.rfl
  have w : (make x t m f v).prior.word.number = x.description.word.number := rfl
  unfold viewOf
  by_cases a : Relevant x
  · by_cases b : m = [] ∧ General x t
    · rw [if_pos (d.mpr ⟨a,b⟩),w]
      split
      · rename_i g
        simp only [exactPluralCall.iff_spec,PluralCallSpec,y,w,← shown_iff,← hidden_iff,
          visibility,omission,Licensed,List.isEmpty_iff]
        cases v <;> simp [a,b,beq_iff_eq.mp g]
      · rename_i g
        simp only [exactGeneralCall.iff_spec,GeneralCallSpec,y,← shown_iff,visibility,
          Licensed,List.isEmpty_iff]
        simp [beq_iff_eq] at g
        simp [a,b,g]
    · rw [if_neg (mt d.mp fun p => b p.2),if_pos (e.mpr a),exactIgnorePrior.iff_spec,
        IgnorePriorSpec,← hidden_iff,omission,z]
      simp [Licensed,a,b]
  · rw [if_neg (mt d.mp fun p => a p.1),if_neg (mt e.mp a),beq_iff_eq,visibility]
    simp [Licensed,a]

end Panini.Whole.Calls
