import Panini.Whole.EtiCore
import Panini.Certified.Particles

/-!
# A short-a preverb linked to the same occurrence

Given a proposed spelling and a list of dependency targets, check
non-substantial use with iṇ and prepose immediately. In particular,
membership of prādi alone cannot stand in for that dependency.
-/

namespace Panini.Whole.Eti
open Batch Certified

structure Left where
  word : String
  targets : List Nat
  deriving Repr

def particle (i : Nat) (b : Left) (tags : List B015.Tag) : Particles.Query :=
  {item := .lexeme b.word, action := ⟨i,.other go.entry,true⟩,
   related := b.targets, result := tags}

def names := [B015.Tag.nipata,.upasarga,.gati]

def place : Person.Placement :=
  ⟨.ordinary,[.nipata,.upasarga,.gati],[],[.particle,.root]⟩

def allowed (i : Nat) (b : Left) :=
  Particles.upasarga (particle i b [.nipata,.upasarga]) &&
    Particles.combined (particle i b names) && Person.preposed place &&
    b.word.toList.getLast? == some 'a'

def Left.front (b : Left) := String.mk b.word.toList.dropLast

def Short (s : String) := s = "pra" ∨ s = "apa" ∨ s = "ava" ∨ s = "upa"

theorem shortlist (s : String) :
    s ∈ B015.pradi ∧ s.toList.getLast? = some 'a' ↔ Short s := by
  constructor
  · rintro ⟨h,k⟩
    simp only [B015.pradi,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with (_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_) <;>
      subst s <;> first | contradiction | unfold Short; decide
  · rintro (rfl|rfl|rfl|rfl) <;> decide

theorem splitWord {s : String} (h : Short s) : String.mk s.toList.dropLast ++ "a" = s := by
  rcases h with (rfl|rfl|rfl|rfl) <;> rfl

theorem labels (i : Nat) (b : Left) :
    allowed i b = true ↔
    Particles.upasargaSpec (particle i b [.nipata,.upasarga]) ∧
    Particles.combinedSpec (particle i b names) ∧ Person.defaultPlacement place ∧
    b.word.toList.getLast? = some 'a' := by
  simp only [allowed,Bool.and_eq_true,Particles.exactUpasarga.iff_spec,
    Particles.exactCombined.iff_spec,Person.exactPrepose.iff_spec,beq_iff_eq,and_assoc]

theorem qualifies (i : Nat) (b : Left) :
    allowed i b = true ↔ Short b.word ∧ i ∈ b.targets := by
  rw [labels,← shortlist]
  have h := (Person.exactPrepose.iff_spec place).mp rfl
  simp [Particles.upasargaSpec,Particles.combinedSpec,h,Particles.pradi,
    Particles.attached,List.mem_iff_append,particle,names,and_assoc,and_comm,and_left_comm]

end Panini.Whole.Eti
