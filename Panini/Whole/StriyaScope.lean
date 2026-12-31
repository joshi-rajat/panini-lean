import Panini.Catalog
import Panini.Certified.Feminines
import Panini.Whole.Pass

/-!
# Nominal, feminine and principal requirements at a catalog location

A filter for additional hypotheses of an actual proposal. Meeting
the inherited requirements by itself does not introduce an affix.
Check validity in the same 3,983-entry inventory as the corpus.
-/

namespace Panini.Whole.Striya
open Catalog Batch Certified Feminines

def sector (r : Ref) : Section :=
  if r.a = 5 then .five else
  if r.a ≠ 4 then .elsewhere else
  if r.p ≠ 1 then .laterInFour else
  if h : r.n-1 < 178 then .firstPada ⟨r.n-1,h⟩ else .elsewhere

def ask (r : Ref) (s : Stem) : Site := ⟨sector r,s.basis,s.gender,s.subordinate⟩

def applies (r : Ref) (s : Stem) :=
  decide (valid r) && imposes .nominalBase (ask r s) &&
    (!(demands (sector r)).contains .feminineStem || imposes .feminineStem (ask r s)) &&
    (!(demands (sector r)).contains .principal || imposes .principal (ask r s))

def Inside (r : Ref) :=
  (r.a = 4 ∧ (r.p ≠ 1 ∨ 2 ≤ r.n)) ∨ r.a = 5

def From (r : Ref) (n : Nat) :=
  r.a = 4 ∧ r.p = 1 ∧ n < r.n ∧ r.n ≤ 81

def Required (r : Ref) (s : Stem) :=
  valid r ∧ Inside r ∧ Nominal s.basis ∧
  (From r 3 → s.basis = .stem ∧ s.gender = .feminine) ∧
  (From r 14 → s.subordinate = false)

theorem first (n : Nat) (h : valid ⟨4,1,n⟩) : 1 ≤ n ∧ n ≤ 178 :=
  ⟨h.2.2.2.2.1,h.2.2.2.2.2⟩

theorem site_iff (r : Ref) (s : Stem) :
    applies r s = true ↔ Required r s := by
  simp only [applies,Required,ask,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,
    exactDomain.iff_spec,exactFeminine.iff_spec,exactPrincipal.iff_spec,and_assoc]
  apply and_congr_right
  intro h
  obtain ⟨a,p,n⟩ := r
  by_cases u : a = 5
  · simp [u,Inside,From,sector,baseScope,demands]
  by_cases v : a = 4
  · subst a
    by_cases j : p = 1
    · subst p
      have z := first _ h
      have m : n - 1 < 178 := by omega
      simp [sector,m,Inside,From,baseScope,striScope,headScope,InSection,demands]
      split <;> try split
      all_goals try split
      all_goals
        by_cases f : s.basis = .stem ∧ s.gender = .feminine <;>
          simp [show (s.gender = .feminine ∧ s.basis = .stem) ↔
            (s.basis = .stem ∧ s.gender = .feminine) from and_comm,f] <;>
          (by_cases b : Nominal s.basis <;> cases d : s.subordinate <;>
            simp [b,d,show Nominal .stem from Or.inl rfl] <;> omega)
    · simp [sector,j,Inside,From,baseScope,demands]
  · simp [sector,u,v,Inside,From,baseScope]

end Panini.Whole.Striya
