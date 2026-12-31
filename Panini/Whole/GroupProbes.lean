import Panini.Whole.GroupSamples
import Panini.Whole.GroupShift
import Panini.Whole.AccentSpan

namespace Panini.Whole.VerbalGroup
open Batch Certified SentenceAccent Repetition.Finite
open B183 (Contour Tone nighata)

namespace Tests

def raw (w : Gati.Word) : Request :=
  ⟨request.head,⟨1,.other "viś",true⟩,[(w,[.udatta])],request.stem,request.ending,
   request.external,request.blame⟩

def pra : Gati.Word := {item := .lexeme "pra",related := [1]}

def good := raw pra

theorem licensed : Licensed good := (admitted good).mp rfl

theorem full_range :
    ∃ x ∈ attachedWord.outputs good, ∃ y ∈ attachedWord.outputs good,
      ∃ z ∈ attachedWord.outputs good, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  apply (attainable good).mpr
  refine ⟨licensed,?_⟩
  have h : input good = request := by rfl
  rw [h]
  exact attained

theorem no_prefix :
    run (raw {pra with related := [2]}) = [] ∧
    run (raw {pra with item := .imitation "pra"}) = [] ∧
    run (raw {pra with item := .lexeme "tiras",meaning := .concealment}) = [] := by
  exact ⟨rfl,rfl,rfl⟩

def quiet := {protect with prefixes := softPrefix.prefixes}

theorem hidden_by_group :
    ¬ Matches protect ∧ Conflict quiet ∧ Matches quiet := by
  have d : Conflict protect := (Tin.disputed ..).mp (by
    change [true] ≠ [true,false]
    decide)
  have u : Conflict quiet := (Tin.disputed ..).mp (by
    change [true] ≠ [true,false]
    decide)
  have k : second protect true := (renewed _ _ [] [] true).mp (by
    change true ∈ [false,true]
    decide)
  have q : second quiet true := k
  have l : second quiet false := (renewed _ _ [] [] false).mp (by
    change false ∈ [false,true]
    decide)
  refine ⟨visible ⟨rfl,rfl⟩ ⟨d,⟨.udatta,by decide,by decide⟩,k,
    .inr (.inr ⟨[.udatta],rfl,.udatta,by decide,by decide⟩)⟩,u,
    merged ⟨rfl,rfl⟩ u ?_ q l ?_⟩
  · change true ∈ [true,false]
    decide
  · change ¬ ∃ p, some [Tone.anudatta] = some p ∧ Prominent p
    simp [Prominent]

end Tests

end Panini.Whole.VerbalGroup
