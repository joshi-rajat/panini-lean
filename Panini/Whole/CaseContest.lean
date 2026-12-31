import Panini.Whole.Cases

/-!
# Competing sets of case choices

Each rule competes with its entire set of possible cases. The
highest score among rules with a nonempty set wins. At a tie the
choices of all top rules survive. This is one precise convention
for comparing priorities with a separately specified interpretation.
-/

namespace Panini.Whole.Cases
open Batch Certified.CaseAssignment
open B063 (Count Case)

structure Contest (I R : Type) where
  rules : List R
  propose : R → Test I

namespace Contest
variable {I R : Type} (p : Contest I R)

def live (v : I) (n : Count) (r : R) :=
  allCases.any fun c => (p.propose r).accept (canonical v n c)

def Active (v : I) (n : Count) (r : R) :=
  ∃ c, (p.propose r).allows (canonical v n c)

theorem live_iff (v : I) (n : Count) (r : R) :
    p.live v n r = true ↔ p.Active v n r := by
  simp [live,List.any_eq_true,all,Test.agrees,Active]

def accept (weight : R → Nat) (q : Query I) :=
  p.rules.any fun a =>
    (p.propose a).accept q && p.rules.all fun b =>
      !(p.live q.input q.number b) || decide (weight b ≤ weight a)

def Top (weight : R → Nat) (v : I) (n : Count) (a : R) :=
  ∀ b ∈ p.rules, p.Active v n b → weight b ≤ weight a

def Wins (weight : R → Nat) (q : Query I) :=
  ∃ a ∈ p.rules, (p.propose a).allows q ∧ p.Top weight q.input q.number a

theorem exact (weight : R → Nat) (q : Query I) :
    p.accept weight q = true ↔ p.Wins weight q := by
  have test (a b : R) :
      (!p.live q.input q.number b || decide (weight b ≤ weight a)) = true ↔
        (p.Active q.input q.number b → weight b ≤ weight a) := by
    cases k : p.live q.input q.number b <;> simp [← live_iff,k]
  simp only [accept,List.any_eq_true,Bool.and_eq_true,Test.agrees,List.all_eq_true,
    test,Wins,Top]

def ranked (weight : R → Nat) : Test I := ⟨p.accept weight,p.Wins weight,p.exact weight⟩

theorem selected (weight : R → Nat) (v : I) (n : Count) (c : Case) :
    (p.ranked weight).plan.permits v n c ↔
      ∃ a ∈ p.rules, (p.propose a).plan.permits v n c ∧ p.Top weight v n a := by rfl


theorem survives (weight : R → Nat) (v : I) (n : Count) :
    (∃ c, (p.ranked weight).plan.permits v n c) ↔ ∃ a ∈ p.rules, p.Active v n a := by
  simp only [selected]
  constructor
  · rintro ⟨c,a,m,k,_⟩
    exact ⟨a,m,c,k⟩
  · rintro ⟨a,m,h⟩
    let scores := (p.rules.filter (p.live v n)).map weight
    have key (t : Nat) : t ∈ scores ↔ ∃ b ∈ p.rules, p.Active v n b ∧ weight b = t := by
      simp [scores,List.mem_map,live_iff,and_assoc]
    have q := (key _).mpr ⟨a,m,h,rfl⟩
    cases e : scores.max? with
    | none =>
      have empty := List.max?_eq_none_iff.mp e
      exact (List.ne_nil_of_mem q empty).elim
    | some t =>
      have tr (x y : Nat) : max x y = x ∨ max x y = y := by omega
      have mx (x y z : Nat) : max y z ≤ x ↔ y ≤ x ∧ z ≤ x := by omega
      obtain ⟨k,bound⟩ := (List.max?_eq_some_iff Nat.le_refl tr mx).mp e
      obtain ⟨r,present,⟨c,law⟩,rfl⟩ := (key _).mp k
      exact ⟨c,r,present,law,fun b j g => bound _ ((key _).mpr ⟨b,j,g,rfl⟩)⟩

end Contest
end Panini.Whole.Cases
