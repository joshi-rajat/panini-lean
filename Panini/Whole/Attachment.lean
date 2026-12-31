import Panini.Whole.Pass
import Panini.PluralTrace
import Panini.Grammar.Paradigm

/-!
# Admission to the common short-a paradigm

The caller supplies an ordinary masculine or neuter short-a stem with
case already assigned and an ordinary cardinal reading. Validity below
checks the spelling interface and positive count, not lexical status.

The two transcriptions of the twenty-one endings differ at two cells.
Retain the technical index throughout, and normalize only the two
citation spellings when moving from the triplets to attachment.
-/
namespace Panini.Whole.Nominal

open Batch Integration
open B063 (Case Count)
open Grammar.Paradigm (Gender)
open Certified.Bases (many few cell exactFew exactMany fewSpec manySpec)
open Certified.Feminines (inflect exactSup isInflection)

structure Request where
  stem : String
  gender : Gender
  cas : Case
  count : Nat
  deriving Repr, DecidableEq

structure Affixed where
  base : String
  gender : Gender
  cas : Case
  num : Count
  suffix : String
  deriving Repr, DecidableEq

def BaseOf (stem base : String) : Prop :=
  stem.data = base.data ++ ['a'] ∧ base.data ≠ [] ∧
    ∀ c ∈ base.data, c ∈ Retroflex.alphabet

theorem parse_iff (stem b : String) : Retroflex.base? stem = some b ↔ BaseOf stem b := by
  simp [Retroflex.accepted_iff, BaseOf, Retroflex.supported, Retroflex.iast]

def Domain (x : Request) := (∃ b, BaseOf x.stem b) ∧ 0 < x.count

def Numbered (k : Nat) : Count → Prop
  | .sg => k = 1
  | .du => k = 2
  | .pl => 3 ≤ k

theorem column (k : Nat) (n : Count) :
    NumberCase.number? k = some n ↔ Numbered k n := by
  obtain ⟨_,s,d,p⟩ := NumberCase.count_iff k
  cases n
  · exact s
  · exact d
  · exact p

def cellIndex (c : Case) (n : Count) : Fin 21 :=
  B018.selectSup (Conflict.Transfer.Trace.row c) (match n with
    | .sg => .eka | .du => .dvi | .pl => .bahu)

def recorded (c : Case) (n : Count) := B018.supNames.get (cellIndex c n)
def notationOf : String → String
  | "su̐" => "su"
  | "ṅasi̐" => "ṅasi"
  | x => x

-- coverage: 4.1.2 | recitations | Match all 21 case-number positions with the two normalized citation spellings and retain duplicate technical forms at different indices.
-- connects: Panini.Batch.B018 | Panini.Certified.Feminines | recitations | Compare the triplet table and grammatical ordering at each individual position.
theorem recitations (c : Case) (n : Count) :
    (cellIndex c n).val = Certified.Feminines.index c n ∧
    notationOf (recorded c n) = B063.sup c n ∧
    (recorded c n ≠ B063.sup c n ↔ n = .sg ∧ (c = .nom ∨ c = .abl)) := by
  cases c <;> cases n <;> decide

def acceptsNumber (c : Case) (k : Nat) (n : Count) :=
  let q : Certified.Bases.Counting :=
    ⟨.nominal (Conflict.Transfer.Trace.row c), some k, .sup (cellIndex c n)⟩
  match n with
  | .pl => many q
  | _ => few q

-- coverage: 1.4.21 | number_iff | The chosen index passes the plural test exactly at counts of three and above.
-- coverage: 1.4.22 | number_iff | The singular and dual certificates apply to the first and second columns at positive counts one and two respectively.
theorem number_iff (c : Case) (k : Nat) (n : Count) :
    acceptsNumber c k n = true ↔ Numbered k n := by
  cases n <;>
    simp only [acceptsNumber, exactMany.iff_spec, exactFew.iff_spec, Numbered,
      manySpec, fewSpec, cell, cellIndex]
  all_goals simp [B018.selectSup, B018.Vacana.col, Fin.mk.injEq]

def attachAt (x : Request) (b : String) (n : Count) : Affixed :=
  ⟨b,x.gender,x.cas,n,B063.sup x.cas n⟩

def produce (x : Request) : Option (Fin 21 × Affixed) := do
  let base ← Retroflex.base? x.stem
  let n ← NumberCase.number? x.count
  let ending := notationOf (recorded x.cas n)
  guard (acceptsNumber x.cas x.count n)
  guard (inflect ⟨.stem,x.stem,x.cas,n,(x.stem,ending)⟩)
  return (cellIndex x.cas n,⟨base,x.gender,x.cas,n,ending⟩)

theorem selected (x : Request) :
    produce x = (Retroflex.base? x.stem).bind (fun b =>
      (NumberCase.number? x.count).map fun n => (cellIndex x.cas n,attachAt x b n)) := by
  unfold produce
  cases h : Retroflex.base? x.stem with
  | none => rfl
  | some b =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases h' : NumberCase.number? x.count with
    | none => rfl
    | some n =>
      have hn := (number_iff x.cas x.count n).mpr ((column x.count n).mp h')
      have hs : inflect ⟨.stem,x.stem,x.cas,n,(x.stem,B063.sup x.cas n)⟩ = true :=
        (exactSup.iff_spec _).mpr ⟨by simp [Certified.Feminines.Nominal],rfl⟩
      simp [(recitations x.cas n).2.1,hn,hs,guard,attachAt]

def Attached (x : Request) (i : Fin 21) (a : Affixed) :=
  ∃ b n, BaseOf x.stem b ∧ Numbered x.count n ∧
    i.val = Certified.Feminines.index x.cas n ∧ a = attachAt x b n

theorem attached_iff (x : Request) (i : Fin 21) (a : Affixed) :
    (i,a) ∈ (produce x).toList ↔ Attached x i a := by
  rw [selected]
  simp only [Option.mem_toList, Option.mem_def, Option.bind_eq_some, Option.map_eq_some',
    Attached, ← parse_iff, ← column, Prod.mk.injEq]
  constructor
  · rintro ⟨b,h,n,k,rfl,rfl⟩
    exact ⟨b,n,h,k,(recitations x.cas n).1,rfl⟩
  · rintro ⟨b,n,h,k,e,rfl⟩
    exact ⟨b,h,n,k,Fin.ext ((recitations x.cas n).1.trans e.symm),rfl⟩

def attachment : Pass Request (Fin 21) Affixed where
  accepts := Domain
  allows := Attached
  run x := (produce x).toList
  checked := attached_iff
  progress x := by
    constructor
    · rintro ⟨⟨b,h⟩,pos⟩
      obtain ⟨n,k⟩ : ∃ n, Numbered x.count n := by
        by_cases one : x.count = 1
        · exact ⟨.sg,one⟩
        by_cases two : x.count = 2
        · exact ⟨.du,two⟩
        exact ⟨.pl,show 3 ≤ x.count by omega⟩
      exact ⟨_,_,b,n,h,k,(recitations x.cas n).1,rfl⟩
    · rintro ⟨_,_,b,n,h,k,_⟩
      refine ⟨⟨b,h⟩,?_⟩
      cases n <;> simp only [Numbered] at k <;> omega

end Panini.Whole.Nominal
