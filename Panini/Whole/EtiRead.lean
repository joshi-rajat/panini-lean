import Panini.Whole.EtiPaths

/-!
# Recover the preverb from the final word

The four spellings here are the comparison language. The reader
also checks the independently supplied dependencies and admissibility
of this particular use of iṇ. It never infers these from the word.
-/

namespace Panini.Whole.Eti
open Batch Certified

def recover : String → Option String
  | "praiti" => some "pra"
  | "apaiti" => some "apa"
  | "avaiti" => some "ava"
  | "upaiti" => some "upa"
  | _ => none

theorem recovered (b : Left) (w : String) :
    recover w = some b.word ↔ Short b.word ∧ w = output b := by
  obtain ⟨s,l⟩ := b
  change recover w = some s ↔ Short s ∧ w = output ⟨s,l⟩
  constructor
  · unfold recover
    split <;> intro h <;> first | contradiction | cases h; exact ⟨by unfold Short; decide,rfl⟩
  · rintro ⟨(rfl|rfl|rfl|rfl),rfl⟩ <;> rfl

def read (x : Request) (targets : List Nat) (w : String) :=
  if admit x && targets.contains x.prior.occurrence then recover w else none

theorem inverse (x : Request) (b : Left) (w : String) :
    read x b.targets w = some b.word ↔ ∃ r, Permits x b r w := by
  simp only [read,split,Selected]
  split
  · rename_i h
    simp only [Bool.and_eq_true,eligible,List.contains_iff_mem] at h
    simp [recovered b,h]
  · rename_i h
    simp only [Bool.and_eq_true,eligible,List.contains_iff_mem] at h
    simp
    exact fun e _ i _ => h ⟨e,i⟩

theorem unambiguous {x x' : Request} {b c : Left} {w : String}
    (u : w ∈ run x b) (v : w ∈ run x' c) : b.word = c.word := by
  obtain ⟨_,s,_,e⟩ := (exact ..).mp u
  obtain ⟨_,t,_,f⟩ := (exact ..).mp v
  exact Option.some.inj (((recovered ..).mpr ⟨s,e⟩).symm.trans ((recovered ..).mpr ⟨t,f⟩))

def exampleRequest : Request :=
  {adadi := [go],time := ⟨8,0,0,⟨6,some 2⟩,[]⟩,
   prior := ⟨7,[],[],[]⟩,party := ⟨2,1⟩}

def upa (i : Nat) : Left := ⟨"upa",[i]⟩

theorem upaiti : run exampleRequest (upa 7) = ["upaiti"] ∧
    run exampleRequest (upa 6) = [] ∧
    run {exampleRequest with party := ⟨2,2⟩} (upa 7) = [] ∧
    run {exampleRequest with time.now := 9} (upa 7) = [] := by decide +kernel

end Panini.Whole.Eti
