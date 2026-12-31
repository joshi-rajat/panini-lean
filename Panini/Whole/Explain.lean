import Panini.Whole.Lexical

/-!
# From a spelling at pause to replayable histories without a case filter
-/

namespace Panini.Whole.Explain
open Nouns Batch
open B063 (Case Count)

def anyCase : Cases.Test (Unit × Entry) where
  accept q := q.affix == B063.sup q.row q.number
  allows q := q.affix = B063.sup q.row q.number
  agrees _ := beq_iff_eq

def histories (w : String) := Lexical.explain anyCase false () w

theorem readings (w : String) :
    (histories w).map Prod.fst = Unknown.identify w := by
  rw [histories,Lexical.project]
  apply List.filter_eq_self.mpr
  intro r _
  exact beq_self_eq_true _

def valid (w : String) (r : Unknown.Reading) (h : History) :=
  let i : Context (Unit × Entry) := ⟨((),r.1),r.1,Lexical.representative r.2.2⟩
  replay anyCase false i (r.2,i.ask r.2.1,h) w

theorem valid_iff (w : String) (r : Unknown.Reading) (h : History) :
    valid w r h = true ↔ (r,h) ∈ histories w := by
  rcases r with ⟨e,c,n⟩
  exact (Lexical.replay_iff anyCase false () w e c n _ h).symm.trans
    (and_iff_left (Lexical.represents n))

theorem bound (w : String) :
    (histories w).length ≤ 6 ∧ ((histories w).length = 6 ↔
      ∃ s b, Integration.Retroflex.base? s = some b ∧ w = b ++ "ābhyām") := by
  rw [← List.length_map (f := Prod.fst), readings]
  exact Capacity.sharp w

end Panini.Whole.Explain
