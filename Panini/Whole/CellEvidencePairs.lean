import Panini.Whole.CellEvidenceRange

/-!
# Four possible pairs of residual readings

The headword and its morphological class and gender are known, but
the number and case are not. Retain different cells with the same word.
The possible pairs depend on both the paradigm and the earlier decision.
-/

namespace Panini.Whole.CellEvidence
open Batch Grammar Nouns Derivation
open B063 (Count Case)
open Paradigm (Cell)

def collisions : List (Cell × Cell) :=
  [((.instr,.du),(.abl,.du)),((.gen,.du),(.loc,.du)),
   ((.acc,.pl),(.abl,.sg)),((.abl,.sg),(.gen,.sg))]

def classified : List Cell → Bool
  | [] | [_] => true
  | [x,y] => collisions.contains (x,y)
  | _ => false

def limit (r : Range) (l : List Cell) :=
  l.filter fun z => (choices r).contains z.1

theorem narrower (l : List Cell) (f : Cell → Bool) (h : classified l = true) :
    classified (l.filter f) = true := by
  rcases l with _|⟨a,_|⟨b,_|⟨c,l⟩⟩⟩
  · rfl
  · cases d : f a <;> simp [d,classified]
  · cases d : f a <;> cases e : f b <;> simp [d,e,classified] <;> simpa [classified] using h
  · contradiction

theorem regular (r : Range) (g : Paradigm.Gender) (c : Case) (n : Count) :
    classified (limit r (Paradigm.readings g c n)) = true := by
  cases r <;> cases g <;> cases c <;> cases n <;> decide +kernel

def ranges := [Range.object,.target,.dependent,.standard]

set_option maxHeartbeats 2000000 in
theorem irregular (v : StemAlternation.Lexeme) :
    ∀ w ∈ (StemAlternation.table v).flatten, ∀ r ∈ ranges,
    classified (limit r (StemAlternation.analyse v w)) = true := by
  cases v <;> rename_i k <;> cases k <;> decide +kernel

theorem possible (e : Entry) (w : String) (r : Range) :
    classified (limit r (analyze e w)) = true := by
  by_cases t : analyze e w = []
  · rw [t]; rfl
  obtain ⟨⟨c,n⟩,m⟩ := List.exists_mem_of_ne_nil _ t
  cases e with
  | ordinary s g =>
    rw [analyze,Paradigm.analyze] at m ⊢
    cases h : Integration.Retroflex.base? s with
    | none => rfl
    | some b =>
      rw [h] at m
      have u : w ∈ Paradigm.forms b g c n := (Paradigm.mem_search_iff ..).mp m
      change classified (limit r (Paradigm.search b g w)) = true
      rw [Paradigm.search_exact u]
      exact regular ..
  | alternating v =>
    change (c,n) ∈ StemAlternation.analyse v w at m
    rw [StemAlternation.analyse,List.mem_filter] at m
    have k : w ∈ (StemAlternation.table v).flatten :=
      List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨(c,n),m.1,rfl⟩,of_decide_eq_true m.2⟩
    exact irregular v w k r (by cases r <;> decide)

end Panini.Whole.CellEvidence
