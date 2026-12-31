import Panini.Whole.TiedRead

/-!
# Counting joint explanations without listing the histories

The two checks use different kinds of evidence. Inconsistent roles
require at most three observed triples to disprove the lexical pair.
The entire unmarked input is checked against a single proposed base.
-/

namespace Panini.Whole.Tied
open Series StreamCut
open Sight (Side Sentence)

variable (j : Side)

def count (u : Sentence) (us : List Sentence) (s : Text) :=
  if (recover j u s).isSome then
    ((pairs j u us).map fun p => if free p then 2 ^ (us.length+1) else 1).sum
  else 0

-- connects: Panini.Whole.SeriesCount | Panini.Whole.TiedRead | counted | Count all records from the shared noun and role alternatives, never listing the role histories.
theorem counted (u : Sentence) (us : List Sentence) (s : Text) :
    count j u us s = (read j u us s).length := by
  cases h : recover j u s with
  | none => simp [count,h,read]
  | some l =>
    simp only [count,h,Option.isSome_some,if_true,read,List.length_flatMap]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p m
    have d := (pairs_iff ..).mp m
    rw [extend,List.length_map,Series.count p _ ((observe ..).mp d.1)]
    rfl

theorem progress (u : Sentence) (us : List Sentence) (s : Text) :
    0 < count j u us s ↔ ∃ v, Licensed j u us s v := by
  rw [counted,List.length_pos_iff_exists_mem]
  simp only [exact]

theorem possible (u : Sentence) (us : List Sentence) (s : Text) :
    (∃ v, Licensed j u us s v) ↔ (∃ js, recover j u s = some js) ∧ pairs j u us ≠ [] := by
  constructor
  · rintro ⟨v,h⟩
    have g := breaks j h
    obtain ⟨x,y,k,t,z⟩ := h
    have d := (readings k u us).mpr ((coherent ..).mp ⟨_,t⟩)
    obtain ⟨_,q⟩ := first d
    exact ⟨⟨_,g⟩,List.ne_nil_of_mem ((pairs_iff ..).mpr ⟨d,((align j q ..).mp z).1⟩)⟩
  · rintro ⟨⟨js,g⟩,m⟩
    obtain ⟨p,h⟩ := List.exists_mem_of_ne_nil _ m
    obtain ⟨d,k⟩ := (pairs_iff ..).mp h
    obtain ⟨_,q⟩ := first d
    obtain ⟨l,t⟩ := (coherent ..).mpr ((readings (sample_pair p) ..).mp d)
    exact ⟨(p,l,js),_,_,sample_pair p,t,(align j q ..).mpr ⟨k,g⟩⟩

-- connects: Panini.Whole.SeriesShort | Panini.Whole.TiedRead | refute | A contradiction between two formats needs at most three of the three-word observations.
theorem refute (u : Sentence) (us : List Sentence) (s : Text)
    (h : ¬ ∃ v, Licensed j u us s v) :
    ∃ vs ⊆ us, vs.length ≤ 2 ∧ ¬ ∃ v, Licensed j u vs s v := by
  refine ⟨extra u us,(Series.take u us).1,(Series.take u us).2,?_⟩
  rw [possible] at h ⊢
  simp only [pairs,reduce u (extra u us)]
  exact h

end Panini.Whole.Tied
