import Panini.Whole.RecitalShort

/-!
# The exact boundary of the compressed lookup

A list supplies the literal members of a proposed additional query.
Some interval in some table can give these answers after expansion
exactly if the two liquids have the same membership. The construction
here addresses one new query, without claiming a joint size bound.
-/

namespace Panini.Whole.Recital
open Certified Technical

def CanAsk (l : List Sound) :=
  ∃ xs lo hi, ∀ q : Phone, q.sound ∈ l ↔ Reads xs lo hi q

theorem separates (l : List Sound) :
    CanAsk l ↔ (.«ṛ» ∈ l ↔ .«ḷ» ∈ l) := by
  constructor
  · rintro ⟨xs,lo,hi,h⟩
    have a := h (phone .«ṛ» 2)
    have b := h (phone .«ḷ» 2)
    rw [member_eq] at a b
    exact a.trans b.symm
  · intro joint
    refine ⟨l,0,l.length,fun q => ?_⟩
    rw [member_eq,← List.map_take,List.take_length,List.drop_zero,List.mem_map]
    constructor
    · intro e
      exact ⟨_,e,rfl⟩
    · rintro ⟨x,h,w⟩
      rcases (equal_rep _ _).mp w with z|⟨rfl,z⟩|⟨rfl,z⟩
      · exact z ▸ h
      · rw [z]; exact joint.mp h
      · rw [z]; exact joint.mpr h

def splitQuery : Code := (.«ḷ»,2)

theorem counterexample :
    splitQuery ∉ inventory ∧ decode splitQuery.1 splitQuery.2 = [.«ḷ»] ∧
      ¬ CanAsk (decode splitQuery.1 splitQuery.2) := by
  rw [separates]
  decide

/-- The same mixed series actually accepts this additional literal
lookup under 1.1.71. Its sole member would exclude the other liquid. -/
theorem literal_split (x : Sound) :
    rangeSpec (query splitQuery 'k' x) ↔ x = .«ḷ» := by
  rw [← exactRange.iff_spec]
  have c : body splitQuery = [unit .«ḷ»] := by decide +kernel
  change (_ && _ && (body splitQuery).contains (unit x)) = true ↔ _
  rw [Bool.and_eq_true,Bool.and_eq_true,c,List.contains_iff_mem,List.mem_singleton]
  have e : unit x = unit .«ḷ» ↔ x = .«ḷ» := ⟨injective,fun h => h ▸ rfl⟩
  rw [e]
  exact ⟨And.right,fun h => ⟨⟨by change (tape[start splitQuery]? == some (.item (unit splitQuery.1))) = true; decide +kernel,
    by change (tape[last splitQuery]?.bind stop == some 'k') = true; decide +kernel⟩,h⟩⟩

-- connects: Panini.Whole.RecitalBudget | Panini.Whole.Recital | boundary | One extra mechanically valid interval suffices to distinguish literal lookup from the family convention regardless of table size.
theorem boundary :
    (∀ p ∈ inventory, CanAsk (decode p.1 p.2)) ∧
    ¬ ∃ xs lo hi, ∀ q : Phone,
      rangeSpec (query splitQuery 'k' q.sound) ↔ Reads xs lo hi q := by
  refine ⟨fun p h => (separates _).mpr (together p h),?_⟩
  rintro ⟨xs,lo,hi,e⟩
  apply counterexample.2.2
  refine ⟨xs,lo,hi,fun q => ?_⟩
  rw [counterexample.2.1,List.mem_singleton,← literal_split]
  exact e q

end Panini.Whole.Recital
