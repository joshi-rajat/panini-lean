import Panini.Whole.SeriesTotal

/-!
# How many different clues can two continuing participants supply?

Read the category of the verb, ignoring which of the three predicates
it expresses. For a fixed lexical pair and fixed direction, the noun
spellings and agreement category are forced. Conversely those three
observations are all the reader needs for the two nouns and direction.
-/

namespace Panini.Whole.Series
open Hearing
open Sight (Side Sentence Participant)
open Batch.B063 (Count)

def number (v : String) : Option Count :=
  [Count.sg,.du,.pl].find? fun n => events.any fun e => v == Sight.finite e n

theorem recognized (e : Sight.Event) (n : Count) : number (Sight.finite e n) = some n := by
  cases e <;> cases n <;> decide +kernel

theorem decodes (v : String) (n : Count) :
    number v = some n ↔ ∃ e, v = Sight.finite e n := by
  constructor
  · intro h
    have r := List.find?_some h
    obtain ⟨e,_,k⟩ := List.any_eq_true.mp r
    exact ⟨e,eq_of_beq k⟩
  · rintro ⟨e,rfl⟩
    exact recognized e n

def clue (u : Sentence) := (u.1,u.2.1,number u.2.2)

theorem signal (p : Pair) (u : Sentence) (a : Side) :
    a ∈ roles p u ↔
    (Sight.role a .first,p.1.2) ∈ Nouns.analyze p.1.1 u.1 ∧
    (Sight.role a .second,p.2.2) ∈ Nouns.analyze p.2.1 u.2.1 ∧
    number u.2.2 = some (controller a p.1 p.2) := by
  rw [option_iff,decodes]
  constructor
  · rintro ⟨r,h,rfl,rfl⟩
    obtain ⟨g,f,k⟩ := (Hearing.exact ..).mp h
    exact ⟨g,f,r.action,k⟩
  · rintro ⟨g,f,e,k⟩
    exact ⟨⟨e,a,p.1,p.2⟩,(Hearing.exact ..).mpr ⟨g,f,k⟩,rfl,rfl⟩

theorem exchange {u v : Sentence} (h : clue u = clue v) (p : Pair) (a : Side) :
    a ∈ roles p u ↔ a ∈ roles p v := by
  obtain ⟨f,g,k⟩ : u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ number u.2.2 = number v.2.2 := by
    simpa [clue] using h
  rw [signal,signal,f,g,k]

theorem entry {g : Group} {u v : String} {a j : Side}
    (h : (Sight.role a j,g.2) ∈ Nouns.analyze g.1 u)
    (k : (Sight.role a j,g.2) ∈ Nouns.analyze g.1 v) :
    u = v := by
  apply Sight.single (person 1 g) (Sight.role a j) (by cases a <;> cases j <;> decide)
  · exact ⟨_,represents _,h⟩
  · exact ⟨_,represents _,k⟩

-- connects: Panini.Whole.SightTest | Panini.Whole.HearingParse | forced | Reusing an agent position forces the same two noun forms and agreement category even if the predicates differ.
theorem forced {p : Pair} {u v : Sentence} {a : Side}
    (h : a ∈ roles p u) (k : a ∈ roles p v) : clue u = clue v := by
  obtain ⟨f,s,t⟩ := (signal ..).mp h
  obtain ⟨b,d,r⟩ := (signal ..).mp k
  exact Prod.ext (entry (g := p.1) (a := a) (j := .first) f b)
    (Prod.ext (entry (g := p.2) (a := a) (j := .second) s d) (t.trans r.symm))

theorem third {p : Pair} {u v w : Sentence} (hu : p ∈ seeds u)
    (hv : p ∈ seeds v) (hw : p ∈ seeds w) (d : clue u ≠ clue v) :
    clue w = clue u ∨ clue w = clue v := by
  obtain ⟨a,f⟩ := (seed_iff ..).mp hu
  obtain ⟨b,g⟩ := (seed_iff ..).mp hv
  obtain ⟨c,h⟩ := (seed_iff ..).mp hw
  by_cases e : c = a
  · exact .inl (forced (e ▸ h) f)
  by_cases j : c = b
  · exact .inr (forced (j ▸ h) g)
  have z : a = b := by cases a <;> cases b <;> cases c <;> simp_all
  exact (d (forced (z ▸ f) g)).elim

end Panini.Whole.Series
