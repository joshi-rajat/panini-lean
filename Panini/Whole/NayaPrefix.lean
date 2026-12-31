import Panini.Whole.NayaRoot

/-!
# A preverb governing this occurrence of ṇīñ

The attachment list may contain repetitions and unrelated targets.
Check the syntactic dependency before testing the phonetic path.
-/

namespace Panini.Whole.Naya
open Batch Certified

inductive Pre where
  | aa | upa | pra | pari
  deriving DecidableEq, Repr

def Pre.text : Pre → String
  | .aa => "ā"
  | .upa => "upa"
  | .pra => "pra"
  | .pari => "pari"

def Pre.name : Pre → B016.Word
  | .aa => .aang
  | .upa => .upa
  | .pra => .pra
  | .pari => .pari

def tag (p : Pre) (i : Nat) (links : List Nat) (tags : List B015.Tag) : Particles.Query :=
  {item := .lexeme p.text,action := ⟨i,.other lead.entry,true⟩,related := links,result := tags}

def attach (p : Pre) (i : Nat) (links : List Nat) :=
  Particles.upasarga (tag p i links [.nipata,.upasarga]) &&
  Particles.combined (tag p i links Eti.names) && Person.preposed Eti.place

theorem tags (p : Pre) (i : Nat) (links : List Nat) :
    attach p i links = true ↔ i ∈ links := by
  have m : p.text ∈ B015.pradi := by cases p <;> decide
  rw [List.mem_iff_append] at m
  have h := (Person.exactPrepose.iff_spec Eti.place).mp rfl
  simp only [attach,Bool.and_eq_true,Particles.exactUpasarga.iff_spec,
    Particles.exactCombined.iff_spec,Person.exactPrepose.iff_spec]
  simp [Particles.upasargaSpec,Particles.combinedSpec,h,Particles.pradi,
    Particles.attached,List.mem_iff_append,tag,Eti.names,m]

open ClusterChanges

def Pre.window : Pre → Span
  | .aa => propose (.plain .aa) []
  | .upa => propose (lit .p) [lit .a]
  | .pra => propose (lit .r) [lit .a]
  | .pari => propose (lit .r) [lit .i]

def restore (p : Pre) (i j : Nat) : Verbal :=
  {w := p.window,source := .upasarga j,node := i,verb := "nī",
   citation := [lit .«ṇ»,.plain .ii,lit .«ñ»]}

def Retracts (p : Pre) := p = .pra ∨ p = .pari

theorem retroflex (p : Pre) (i j : Nat) :
    restored (restore p i j) = true ↔ i = j ∧ Retracts p := by
  rw [exactRestore.iff_spec,RestoredSpec,Prefix]
  have a : InitialN (restore p i j) := ⟨rfl,_,rfl⟩
  have b : Changes (restore p i j).w := by
    cases p <;> rfl
  have k : Path (restore p i j).w ↔ Retracts p := by
    change Path p.window ↔ _
    rw [← sound_iff]
    unfold Retracts
    cases p <;> decide
  simp only [k,a,b,true_and,and_true]
  simp [restore,and_comm,eq_comm]

end Panini.Whole.Naya
