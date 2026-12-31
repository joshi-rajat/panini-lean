import Panini.Whole.ShortGrant

/-!
# Counting spellings after optional shortening

Use the independent conditions for each extra permission. A
shortening option adds one new spelling except in the precise
collision already proved for uñ before non-Vedic iti.
-/

namespace Panini.Whole.ShortGrant
open WordContact
open Pragrhya (Form)
open TimedIk (Left actual)

theorem all_answers (w : Form) (n : Next) (c : Conditions)
    (x : Left) (h : phone w.last = actual x.vowel) (ys : Phrase) :
    ys ∈ answers w n c ↔ Spells w n ys ∨
      (Entitled w n .plain ∧ (∃ r, Ground x n c r) ∧
       ys = join w n [oral (.p x.vowel.base),oral n.onset]) := by
  rw [answers_iff,surfaces_exact _ _ _ x h]

theorem count (w : Form) (n : Next) (c : Conditions)
    (x : Left) (h : phone w.last = actual x.vowel) :
    (answers w n c).length =
      if w = .un ∧ n.context = .nonVedicIti then 3
      else if reasons w n c = [] then 1 else 2 := by
  have k := ik_count w n x h
  rw [answers]
  by_cases e : reasons w n c = []
  · simp [e,k]
  have p := ((nonempty_iff w n c x h).mp e).1
  simp only [e,if_false,false_or,overlap w n x h p,← before_iti]
  split <;> simp_all

theorem two (w : Form) (n : Next) (c : Conditions)
    (x : Left) (h : phone w.last = actual x.vowel) :
    (answers w n c).length = 2 ↔
      ¬ (w = .un ∧ n = .iti false) ∧ Entitled w n .plain ∧ ∃ r, Ground x n c r := by
  rw [count _ _ _ x h,← before_iti,← nonempty_iff _ _ _ x h]
  split <;> simp_all

theorem three (w : Form) (n : Next) (c : Conditions)
    (x : Left) (h : phone w.last = actual x.vowel) :
    (answers w n c).length = 3 ↔ w = .un ∧ n = .iti false := by
  rw [count _ _ _ x h,← before_iti]
  split
  · exact iff_of_true rfl (by assumption)
  · refine iff_of_false ?_ (by assumption)
    split <;> decide

end Panini.Whole.ShortGrant
