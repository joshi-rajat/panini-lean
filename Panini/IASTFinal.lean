import Std

/-!
# Last-letter tests on normalized lexical keys

In an unbroken lexical key, final ai and au denote the diphthongs.
An intended hiatus requires an explicit boundary. We only disambiguate
short i and u here. Other arguments test a literal final character.
This is not a segmentation of arbitrary continuous IAST text.
-/
namespace Panini.IASTFinal

def matchesEnd (s : String) (c : Char) : Bool :=
  if c == 'i' || c == 'u' then
    s.toList.getLast? == some c && s.toList.dropLast.getLast? != some 'a'
  else s.toList.getLast? == some c

def Ending (s : String) (c : Char) : Prop :=
  if c = 'i' ∨ c = 'u' then
    ∃ xs, s.toList = xs ++ [c] ∧ xs.getLast? ≠ some 'a'
  else ∃ xs, s.toList = xs ++ [c]

theorem exact (s : String) (c : Char) : matchesEnd s c ↔ Ending s c := by
  simp only [matchesEnd,Ending,Bool.or_eq_true,beq_iff_eq]
  split
  · simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne,List.getLast?_eq_some_iff]
    constructor
    · rintro ⟨⟨xs,h⟩,n⟩
      rw [h,List.dropLast_concat] at n
      exact ⟨xs,h,n⟩
    · rintro ⟨xs,h,n⟩
      exact ⟨⟨xs,h⟩,by rwa [h,List.dropLast_concat]⟩
  · simp only [beq_iff_eq,List.getLast?_eq_some_iff]

theorem diphthongs (p : String) :
    matchesEnd (p ++ "ai") 'i' = false ∧ matchesEnd (p ++ "au") 'u' = false := by
  change matchesEnd (p ++ String.mk ['a','i']) 'i' = false ∧
    matchesEnd (p ++ String.mk ['a','u']) 'u' = false
  simp [matchesEnd,String.toList,String.data_append,List.dropLast_append_of_ne_nil]

end Panini.IASTFinal
