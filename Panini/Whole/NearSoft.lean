import Panini.Whole.NearAdhas

/-!
# A haś onset in ordinary IAST

The first character determines membership even where there
are two parses of the initial stop and h. The one-character
representative is used only for the boundary test. The complete
spelling of the noun is retained.
-/

namespace Panini.Whole.Near
open Batch Certified
open Repetition (Form Nearness)

open Integration

def soft : Char → Option B126.Phone
  | 'h' => some (.p .h) | 'y' => some (.p .y) | 'v' => some (.p .v)
  | 'r' => some (.p .r) | 'l' => some (.p .l) | 'ñ' => some (.p .«ñ»)
  | 'm' => some (.p .m) | 'ṅ' => some (.p .«ṅ») | 'ṇ' => some (.p .«ṇ»)
  | 'n' => some (.p .n) | 'j' => some (.p .j) | 'b' => some (.p .b)
  | 'g' => some (.p .g) | 'ḍ' => some (.p .«ḍ») | 'd' => some (.p .d)
  | _ => none

def first (w : String) := w.data.head?.bind soft
def Soft (w : String) := (first w).isSome = true

theorem classified {w : String} {x} (a : first w = some x) :
    Ru.zone (some x) = .hash ∧ Ru.spell [x] ++ String.mk w.data.tail = w := by
  unfold first at a
  obtain ⟨c,h,g⟩ := Option.bind_eq_some.mp a
  obtain ⟨zs,q⟩ := List.head?_eq_some_iff.mp h
  have v : Ru.zone (some x) = .hash ∧ Ru.spell [x] = String.mk [c] := by
    unfold soft at g
    split at g <;> try contradiction
    all_goals cases g <;> exact ⟨rfl,rfl⟩
  refine ⟨v.1,?_⟩
  rw [v.2,q]
  apply congrArg String.mk (a₁ := (String.mk [c] ++ String.mk (c :: zs).tail).data)
    (a₂ := w.data)
  rw [q]
  rfl

theorem soft_iff (x : B163.Phone) (w : String) :
    Soft (Nasal.iast x ++ w) ↔ Ru.zone (some (Grammar.Phonemes.to126 x)) = .hash := by
  cases x with
  | listed sym => cases sym <;>
      simp only [Soft,first,Nasal.iast,String.data_append,List.cons_append,List.head?_cons] <;> decide
  | _ => simp only [Soft,first,Nasal.iast,String.data_append,List.cons_append,List.head?_cons] <;> decide

theorem segmentations {x : B163.Phone} {xs : B163.Stem} {w : String}
    (h : x :: xs ∈ Grammar.Phonemes.readIAST w) :
    Soft w ↔ Ru.zone (some (Grammar.Phonemes.to126 x)) = .hash := by
  rw [← (Grammar.Phonemes.mem_readIAST ..).mp h]
  change Soft (Nasal.spell ([x] ++ xs)) ↔ _
  rw [Grammar.Phonemes.spell_append]
  simpa [Nasal.spell,String.join] using soft_iff x (Nasal.spell xs)

def finalS (b w : String) :=
  (first w).toList.flatMap fun x =>
    ((Ru.grammar Ru.chosen).outputs {body := b,right := [x]}).map
      (· ++ String.mk w.data.tail)

theorem outer (b w : String) :
    finalS b w = if (first w).isSome then [b ++ "o" ++ w] else [] := by
  unfold finalS
  cases a : first w with
  | none => rfl
  | some x =>
    obtain ⟨z,h⟩ := classified a
    simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      Ru.actual,Ru.schedule]
    have v : Ru.zone (Ru.Site.onset {body := b,right := [x]}) = .hash := z
    rw [v]
    change [b ++ ("o" ++ Ru.spell [x]) ++ String.mk w.data.tail] = [b ++ "o" ++ w]
    simp only [String.append_assoc,h]

end Panini.Whole.Near
