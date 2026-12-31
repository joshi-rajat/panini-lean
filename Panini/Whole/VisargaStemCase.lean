import Panini.Whole.VisargaStemBound
import Panini.Whole.SatReader

/-!
# Replay against a case rule

Check the actual affix in the history. Derive its identity with the
citation in the independent case specification before applying that
specification. A representative plural can stand for any larger count.
-/

namespace Panini.Whole.VisargaStem
open Batch
open B063 (Case Count)
open Nouns (Entry History)
open Unknown (Reading)

variable {I : Type} (p : Cases.Test I)

def validIn (i : I) (w : String) (r : Reading) (h : History) :=
  valid w r h && p.accept ⟨i,r.2.2,r.2.1,Nouns.citation h⟩

def historiesIn (i : I) (w : String) :=
  (explain w).filter fun t => p.accept (Cases.canonical i t.1.2.2 t.1.2.1)

theorem accepts (i : I) (w : String) (e : Entry) (c : Case) (n : Count)
    (h : History) :
    validIn p i w (e,c,n) h = true ↔ valid w (e,c,n) h = true ∧ p.plan.permits i n c := by
  rw [validIn,Bool.and_eq_true]
  apply and_congr_right
  intro t
  rw [valid,replay_iff] at t
  have q := issued _ _ _ n (Lexical.represents n) t
  simp only [q,p.agrees]
  rfl

theorem checked (i : I) (w : String) (e : Entry) (c : Case) (n : Count) (h : History) :
    validIn p i w (e,c,n) h = true ↔ ((e,c,n),h) ∈ historiesIn p i w := by
  rw [accepts,historiesIn,List.mem_filter,valid_iff,p.agrees]
  rfl

theorem follows (s : Bool) (i : I) (w : String) (e : Entry) (c : Case) (n : Count)
    (k : Nat) (h : History) :
    (validIn p i w (e,c,n) h = true ∧ Nominal.Numbered k n) ↔
      (((c,n),⟨e,c,k⟩,h),w) ∈ derives p.plan s ⟨i,e,k⟩ := by
  rw [accepts,and_right_comm,every_count w e c n k h s,exact,full]
  simp only [Licensed,Nouns.Context.ask,true_and,and_comm,and_left_comm,and_assoc]

theorem participle (i : Participle.Object) (w : String)
    (e : Entry) (c : Case) (n : Count) (h : History) :
    ((e,c,n),h) ∈ historiesIn Participle.test i w ↔
      ((e,c,n),h) ∈ explain w ∧ Participle.Allowed i c := by
  rw [← checked,accepts,valid_iff,Participle.permits]

end Panini.Whole.VisargaStem
