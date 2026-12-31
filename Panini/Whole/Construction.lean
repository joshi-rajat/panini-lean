import Panini.Whole.Nominal
import Panini.Derivation.CaseRealization

/-!
# Giving the noun a case

A construction takes analyzed contextual evidence and an ordinary
lexical entry. Its independent interpretation can license zero, one or
several cases. The proof carries each choice all the way to the surface.
-/

namespace Panini.Whole
open Batch Integration Grammar Nominal
open B063 (Case Count)
open Paradigm (Cell Gender)
open Derivation

structure Construction (I : Type) where
  rows : I → Roles.Choices
  permits : I → Count → Case → Prop
  exactRows : ∀ i n c, c ∈ rows i (Roles.nominalCount n) ↔ permits i n c

namespace Construction
variable {I : Type}

structure Input (I : Type) where
  context : I
  stem : String
  gender : Gender
  count : Nat

def Input.request (i : Input I) (c : Case) : Request :=
  ⟨i.stem,i.gender,c,i.count⟩

variable (p : Construction I)

def Valid (i : Input I) :=
  (∃ b, BaseOf i.stem b) ∧ ∃ n c, Numbered i.count n ∧ p.permits i.context n c

def Selects (i : Input I) (cn : Cell) (x : Request) :=
  (∃ b, BaseOf i.stem b) ∧ Numbered i.count cn.2 ∧ p.permits i.context cn.2 cn.1 ∧
  x = i.request cn.1

def select (i : Input I) : List (Cell × Request) :=
  if (Retroflex.base? i.stem).isSome then
    (NumberCase.number? i.count).toList.flatMap fun n =>
      (p.rows i.context (Roles.nominalCount n)).map fun c => ((c,n),i.request c)
  else []

theorem select_exact (i : Input I) (cn : Cell) (x : Request) :
    (cn,x) ∈ p.select i ↔ p.Selects i cn x := by
  rcases cn with ⟨c,n⟩
  simp only [select,Selects,← parse_iff,← column,← p.exactRows]
  cases hb : Retroflex.base? i.stem <;>
    simp [List.mem_flatMap,Option.mem_toList,Option.mem_def,eq_comm (a := x),and_assoc]
  constructor
  · rintro ⟨m,hm,d,hd,rfl,rfl,rfl⟩
    exact ⟨hm,hd,rfl⟩
  · rintro ⟨hn,hc,rfl⟩
    exact ⟨n,hn,c,hc,rfl,rfl,rfl⟩

def selection : Pass (Input I) Cell Request where
  accepts := p.Valid
  allows := p.Selects
  run := p.select
  checked := p.select_exact
  progress i := by
    constructor
    · rintro ⟨b,n,c,k,h⟩
      exact ⟨(c,n),_,b,k,h,rfl⟩
    · rintro ⟨⟨c,n⟩,_,b,k,h,_⟩
      exact ⟨b,n,c,k,h⟩

theorem safe (split : Bool) : p.selection.Feeds (grammar split) := by
  rintro i ⟨c,n⟩ x ⟨b,k,_,rfl⟩
  refine ⟨b,show 0 < i.count from ?_⟩
  change Numbered i.count n at k
  cases n <;> simp only [Numbered] at k <;> omega

abbrev Path := Cell × Request × History

def derive (split : Bool) : Pass (Input I) Path String :=
  p.selection.chain (grammar split) (p.safe split)

theorem history_iff (split : Bool) (i : Input I) (t : Path) (word : String) :
    (t,word) ∈ (p.derive split).run i ↔
      p.Selects i t.1 t.2.1 ∧ Licenses t.2.1 t.2.2 word :=
  (p.derive split).checked i t word

theorem domain_iff (split : Bool) (i : Input I) :
    (p.derive split).run i ≠ [] ↔ p.Valid i := ((p.derive split).productive i).symm

theorem every_case (split : Bool) (i : Input I) (cn : Cell) (x : Request)
    (h : p.Selects i cn x) :
    ∃ hist w, ((cn,x,hist),w) ∈ (p.derive split).run i :=
  p.selection.continues (grammar split) (p.safe split) ((p.select_exact _ _ _).mpr h)

theorem number_unique {k n m} (hn : Numbered k n) (hm : Numbered k m) : n = m :=
  Option.some.inj (((column k n).mpr hn).symm.trans ((column k m).mpr hm))

/-- A word surviving the inverse analysis already witnesses successful
stem admission, so that condition can be dropped from the right side. -/
theorem readback (split : Bool) (i : Input I) (c : Case) (n : Count) (word : String) :
    (∃ x h, (((c,n),x,h),word) ∈ (p.derive split).run i) ↔
      Numbered i.count n ∧ p.permits i.context n c ∧
      (c,n) ∈ Paradigm.analyze i.stem i.gender word := by
  simp only [history_iff, Selects]
  constructor
  · rintro ⟨x,h,⟨_,hn,hc,rfl⟩,hw⟩
    obtain ⟨m,hm,hread⟩ := (inverse _ _).mp ⟨h,hw⟩
    obtain rfl := number_unique hn hm
    exact ⟨hn,hc,hread⟩
  · rintro ⟨hn,hc,hr⟩
    obtain ⟨h,hw⟩ := (inverse (i.request c) word).mpr ⟨n,hn,hr⟩
    obtain ⟨b,_,hb,_⟩ := hw.1
    exact ⟨_,h,⟨⟨b,hb⟩,hn,hc,rfl⟩,hw⟩

-- connects: Panini.Whole.Nominal | Panini.Derivation.CaseRealization | crosscheck | Keep each construction reading and both pause alternatives when projecting away the full nominal history.
theorem crosscheck (split : Bool) (i : Input I) (cn : Cell) (word : String) :
    (∃ x h, ((cn,x,h),word) ∈ (p.derive split).run i) ↔
      (cn,word) ∈ CaseRealization.generate (p.rows i.context) i.stem i.gender i.count := by
  rcases cn with ⟨c,n⟩
  rw [p.readback,CaseRealization.generate_iff,CaseRealization.mem_analyze,
    column,p.exactRows,and_comm (a := p.permits _ _ _)]

end Construction
end Panini.Whole
