import Panini.Whole.RuInverse
import Panini.Whole.Capacity

/-!
# Five labels without the argument context, at most two with it
-/

namespace Panini.Whole.Ru.Noun
open Batch Nominal Construction
open B063 (Case Count)
open Grammar.Paradigm (Gender)

open Certified.CaseAssignment

def openRows : Construction Unit where
  rows _ _ := Cases.allCases
  permits _ _ _ := True
  exactRows _ _ c := iff_of_true (Cases.all c) trivial

theorem distinct {I : Type} (p : Construction I) (a : Policy) (r : Right) (x : I) (w : String) :
    (analyze p a r x w).Nodup := by
  simp only [analyze]
  split
  · apply List.Nodup.sublist List.filter_sublist
    simp [cells]
  · simp

theorem lexical {I : Type} {p : Construction I} {a r} {x : I} {w s g c n}
    (h : (s,g,c,n) ∈ analyze p a r x w) : s = restore (extract r.sounds w) n := by
  obtain ⟨_,k,_,_,j⟩ := (entry ..).mp h
  have z := recover j
  change extract r.sounds w = _ at z
  rw [z]
  exact (restores k n).symm

theorem unmarked {I : Type} (p : Construction I) (a : Policy) (r : Right) (x : I)
    (w s : String) (g : Gender) (c : Case) (n : Count) :
    (s,g,c,n) ∈ analyze p a r x w ↔
      (s,g,c,n) ∈ analyze openRows a r () w ∧ p.permits x n c := by
  simp only [entry,openRows,true_and]
  exact ⟨fun ⟨b,v,k,j,l⟩ => ⟨⟨b,v,j,l⟩,k⟩,fun ⟨⟨b,v,j,l⟩,k⟩ => ⟨b,v,k,j,l⟩⟩

def bare (a : Policy) (r : Right) (w : String) := analyze openRows a r () w
def lookup (a : Policy) (r : Right) (x : Argument) (w : String) :=
  analyze Arguments.simple.plan a r x w

theorem choice (x : Argument) (n : Count) (c : Case) :
    Arguments.simple.plan.permits x n c ↔
      (Unexpressed x ∧ c = Arguments.row x.target.role) ∨ (¬Unexpressed x ∧ c = .nom) := by
  change Arguments.Prescribed (Cases.canonical x n c) ↔ _
  simp [Arguments.Prescribed]
  rfl

theorem selection (a : Policy) (r : Right) (x : Argument) (w s : String)
    (g : Gender) (c : Case) (n : Count) :
    (s,g,c,n) ∈ lookup a r x w ↔
      (s,g,c,n) ∈ bare a r w ∧
      ((Unexpressed x ∧ c = Arguments.row x.target.role) ∨ (¬Unexpressed x ∧ c = .nom)) := by
  rw [lookup,unmarked,choice,bare]

theorem fixed {a r x w s g c n} (h : (s,g,c,n) ∈ lookup a r x w) :
    (¬Unexpressed x ∧ c = .nom ∧ n = .sg ∧ g = .masc) ∨
    (Unexpressed x ∧ c = Arguments.row x.target.role ∧ n = .pl) := by
  obtain ⟨v,j⟩ := (selection ..).mp h
  obtain ⟨_,_,_,k,_⟩ := (entry ..).mp v
  rcases k with ⟨rfl,rfl,rfl⟩|⟨f,rfl⟩
  · exact .inl ⟨(j.resolve_left (fun y => by
      have z (l : Role) : Case.nom ≠ Arguments.row l := by cases l <;> decide
      exact z _ y.2)).1,rfl,rfl,rfl⟩
  · obtain ⟨i,o⟩ := j.resolve_right (fun z => by
      rw [z.2] at f
      simp at f)
    exact .inr ⟨i,o,rfl⟩

theorem limit (a : Policy) (r : Right) (x : Argument) (w : String) :
    (lookup a r x w).length ≤ if pending x then 2 else 1 := by
  let b := extract r.sounds w
  have h : pending x = true ↔ Unexpressed x := Certified.CaseAssignment.exactScope.iff_spec _
  split
  · have j := h.mp ‹_›
    let c := Arguments.row x.target.role
    let s := restore b .pl
    let ys : List Analysis := [(s,.masc,c,.pl),(s,.neuter,c,.pl)]
    change _ ≤ ys.length
    apply Capacity.bound_by_cover (distinct ..)
    rintro ⟨u,g,d,n⟩ k
    obtain ⟨_,rfl,rfl⟩ := (fixed k).resolve_left (fun z => z.1 j)
    obtain rfl := lexical k
    cases g <;> simp [ys,s,c,b]
  · have j := mt h.mpr ‹_›
    let ys : List Analysis := [(restore b .sg,.masc,.nom,.sg)]
    change _ ≤ ys.length
    apply Capacity.bound_by_cover (distinct ..)
    rintro ⟨u,g,d,n⟩ k
    obtain ⟨_,rfl,rfl,rfl⟩ := (fixed k).resolve_right (fun z => j z.1)
    rw [lexical k]
    exact List.mem_singleton_self _

end Panini.Whole.Ru.Noun
