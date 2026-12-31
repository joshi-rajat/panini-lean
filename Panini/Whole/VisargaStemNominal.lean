import Panini.Whole.VisargaStemLex
import Panini.Whole.Alternating

/-!
# Inflection across the extended spelling interface

Retain the complete base in the derivation. Carry the same 21
technical indices into the existing conflict and surface passes.
-/

namespace Panini.Whole.VisargaStem
open Integration Batch
open Nominal (Request History Affixed attachAt Numbered cellIndex suffixes)

def choose (x : Request) : Option (Fin 21 × Affixed) := do
  let b ← read x.stem
  let n ← NumberCase.number? x.count
  guard (Nominal.acceptsNumber x.cas x.count n)
  let tag := Nominal.notationOf (Nominal.recorded x.cas n)
  return (cellIndex x.cas n,⟨b,x.gender,x.cas,n,tag⟩)

theorem choose_eq (x : Request) :
    choose x = (read x.stem).bind (fun b =>
      (NumberCase.number? x.count).map fun n => (cellIndex x.cas n,attachAt x b n)) := by
  unfold choose
  cases read x.stem with
  | none => rfl
  | some b =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    cases h : NumberCase.number? x.count with
    | none => rfl
    | some n =>
      have j := (Nominal.number_iff x.cas x.count n).mpr ((Nominal.column ..).mp h)
      simp [j,guard,(Nominal.recitations x.cas n).2.1,attachAt]

def Attachment (x : Request) (i : Fin 21) (a : Affixed) :=
  ∃ b n, Base x.stem b ∧ Numbered x.count n ∧
    i.val = Certified.Feminines.index x.cas n ∧ a = attachAt x b n

def attach : Pass Request (Fin 21) Affixed where
  accepts x := (∃ b, Base x.stem b) ∧ 0 < x.count
  allows := Attachment
  run x := (choose x).toList
  checked x i a := by
    rw [choose_eq]
    simp only [Option.mem_toList, Option.mem_def, Option.bind_eq_some, Option.map_eq_some',
      Attachment, ← reads, ← Nominal.column, Prod.mk.injEq]
    constructor
    · rintro ⟨b,h,n,k,rfl,rfl⟩
      exact ⟨b,n,h,k,(Nominal.recitations x.cas n).1,rfl⟩
    · rintro ⟨b,n,h,k,e,rfl⟩
      exact ⟨b,h,n,k,Fin.ext ((Nominal.recitations x.cas n).1.trans e.symm),rfl⟩
  progress x := by
    rw [Alternating.has_number]
    constructor
    · rintro ⟨⟨b,h⟩,n,k⟩
      exact ⟨_,_,b,n,h,k,(Nominal.recitations x.cas n).1,rfl⟩
    · rintro ⟨_,_,b,n,h,j,_⟩
      exact ⟨⟨b,h⟩,n,j⟩

theorem safe (s : Bool) : attach.Feeds (suffixes s) := by
  rintro x i a ⟨_,_,_,_,_,rfl⟩
  rfl

def grammar (s : Bool) := attach.chain (suffixes s) (safe s)

theorem histories (s : Bool) (x : Request) (h : 'ḥ' ∉ x.stem.data) :
    (grammar s).run x = (Nominal.grammar s).run x := by
  have e : choose x = Nominal.produce x := by
    rw [choose_eq,unchanged _ h,Nominal.selected]
  simp only [grammar,Nominal.grammar,Pass.chain,attach,Nominal.attachment,e]

def reference (x : Request) : List String :=
  ((read x.stem).toList).flatMap fun b =>
    (NumberCase.number? x.count).toList.flatMap fun n =>
      Grammar.Paradigm.forms b x.gender x.cas n

theorem agreement (s : Bool) (x : Request) :
    (grammar s).outputs x = reference x := by
  rw [grammar,Pass.outputs_chain]
  change ((choose x).toList.map Prod.snd).flatMap _ = _
  rw [choose_eq]
  cases h : read x.stem <;> cases k : NumberCase.number? x.count <;>
    simp [reference,h,k,Nominal.continuation]

def parse (stem : String) (g : Grammar.Paradigm.Gender) (w : String) :=
  (read stem).toList.flatMap fun b => Grammar.Paradigm.search b g w

theorem inverse (s : Bool) (x : Request) (w : String) :
    w ∈ (grammar s).outputs x ↔
      ∃ n, Numbered x.count n ∧ (x.cas,n) ∈ parse x.stem x.gender w := by
  rw [agreement]
  simp only [reference,parse,List.mem_flatMap,Option.mem_toList,Option.mem_def,
    Grammar.Paradigm.mem_search_iff,Nominal.column]
  exact ⟨fun ⟨b,h,n,k,t⟩ => ⟨n,k,b,h,t⟩,fun ⟨n,k,b,h,t⟩ => ⟨b,h,n,k,t⟩⟩

end Panini.Whole.VisargaStem
