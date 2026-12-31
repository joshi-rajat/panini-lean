import Panini.Whole.CitedRun

/-!
# What a cited word identifies

Even when raw count is missing, these rows of a fixed lexical entry
identify a single cell once the participant role is known. This
qualifier matters at the dual. Both the third and fourth rows use
the same dual surface form.
-/

namespace Panini.Whole.Citation
open Batch Grammar
open B063 (Count)

def form (l : Lexeme) (b : String) (n : Count) (t : Slot) :=
  Paradigm.form b l.gender (cas t) n

theorem single (l : Lexeme) (b : String) (n : Count) (t : Slot) :
    Paradigm.forms b l.gender (cas t) n = [form l b n t] := by
  have k := Paradigm.alternatives b l.gender (cas t) n
  have ne : cas t ≠ .abl := by cases t <;> decide
  simp [ne] at k
  obtain ⟨u,e⟩ := List.length_eq_one_iff.mp k
  have m := Paradigm.form_mem b l.gender (cas t) n
  rw [e,List.mem_singleton] at m
  rw [e,← m]
  rfl

theorem as_word {l : Lexeme} {b : String} (h : Valid l b) (n : Count) (t : Slot) :
    (proposal l b n t).read = some (form l b n t) := by
  have m := rendered h n t
  rw [single] at m
  cases j : (proposal l b n t).read <;> simp [j] at m <;> rw [m]

theorem observe (s : Bool) (i : Input) (b : String) (n : Count) (t : Slot) (w : String) :
    (∃ x h, (((b,n,t),x,h),w) ∈ (grammar s).run i) ↔
      Suits i b n t ∧ form i.word b n t = w := by
  rw [transmitted]
  apply and_congr_right
  intro e
  rw [as_word e.1,Option.some.injEq]

def Compatible (g : Paradigm.Gender) (t u : Slot) (n m : Count) :=
  (cas u,m) ∈ Paradigm.readings g (cas t) n

theorem same_cell {l : Lexeme} {b : String} {t u : Slot} {n m : Count}
    (a : form l b n t = form l b m u) :
    n = m ∧ (t = u ∨ (n = .du ∧
      ((t = .means ∧ u = .recipient) ∨ (t = .recipient ∧ u = .means)))) := by
  have con : Compatible l.gender t u n m := by
    have h := Paradigm.form_mem b l.gender (cas t) n
    unfold Compatible
    rw [← Paradigm.search_exact h,Paradigm.mem_search_iff]
    rw [form,form] at a
    rw [a]
    exact Paradigm.form_mem ..
  unfold Compatible at con
  revert con
  generalize l.gender = g
  cases g <;> cases t <;> cases u <;> cases n <;> cases m <;> decide +kernel

theorem exclusive {i : Context} {t u : Slot} {l : Lexeme} {b : String} {n m : Count}
    (p : Suitable i t) (q : Suitable i u)
    (e : form l b n t = form l b m u) : n = m ∧ t = u := by
  obtain ⟨v,h⟩ := same_cell e
  refine ⟨v,h.resolve_right ?_⟩
  rintro ⟨_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;> simp [Suitable] at p q <;>
    simp_all

end Panini.Whole.Citation
