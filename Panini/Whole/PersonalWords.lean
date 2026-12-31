import Panini.Whole.Alternating
import Panini.Whole.PersonalComparison
import Panini.Whole.Cases

/-!
# From ordinary cardinal number and case to a full pronoun

Inputs supply personal reference and case. The lexical item is
independent, without a special plural reading. For a proposed output
we can use either derivation to check its spelling at pause.
-/

namespace Panini.Whole.Personal
open Batch Certified
open B063 (Case Count)
open B169 (Person Register Letters)
open Declension.Personal (Op Change Region replacement)

structure Input where
  person : Person
  cas : Case
  count : Nat

def key (p : Person) := String.mk (B169.original p)

def accepts (x : Cell) (count : Nat) :=
  let citation := Nominal.notationOf (Nominal.recorded x.row x.number)
  Nominal.acceptsNumber x.row count x.number &&
    Feminines.inflect ⟨.stem,key x.person,x.row,x.number,key x.person,citation⟩

theorem accepts_iff (x : Cell) (count : Nat) :
    accepts x count = true ↔ Nominal.Numbered count x.number := by
  have s := (Nominal.recitations x.row x.number).2.1
  simp [accepts,s,Nominal.number_iff,Feminines.exactSup.iff_spec,Feminines.isInflection,
    Feminines.Nominal]

def pick (i : Input) (n : Count) : Cell := ⟨i.person,i.cas,n⟩

def decideCell (i : Input) : Option Cell := do
  let n ← Integration.NumberCase.number? i.count
  let x := pick i n
  guard (accepts x i.count)
  return x

def CellOf (i : Input) (x : Cell) :=
  x.person = i.person ∧ x.row = i.cas ∧ Nominal.Numbered i.count x.number

theorem picked (i : Input) (x : Cell) :
    decideCell i = some x ↔ CellOf i x := by
  simp only [decideCell,Option.bind_eq_bind,Option.bind_eq_some,guard,accepts_iff,
    Nominal.column]
  constructor
  · rintro ⟨n,h,k⟩
    have p : Nominal.Numbered i.count (pick i n).number := h
    simp [accepts_iff,p] at k
    subst x
    exact ⟨rfl,rfl,h⟩
  · obtain ⟨p,c,n⟩ := x
    rintro ⟨rfl,rfl,k⟩
    exact ⟨n,k,by simpa [accepts_iff,pick] using k⟩

abbrev Record := Cell × History

def generate (r : Register) (i : Input) : List (Record × String) :=
  (decideCell i).toList.map fun x =>
    let h := history r x
    ((x,h),render x h)

def Allows (r : Register) (i : Input) (h : Record) (w : String) :=
  CellOf i h.1 ∧ Replay r h.1 h.2 ∧ w = other r h.1

-- connects: Panini.Whole.PersonalReplay | Panini.Whole.Attachment | certified | Check cardinality and original sup before the three personal-pronoun edits, and compare the full word at pause.
theorem certified (r : Register) (i : Input) (h : Record) (w : String) :
    (h,w) ∈ generate r i ↔ Allows r i h w := by
  obtain ⟨x,u⟩ := h
  simp only [generate,List.mem_map,Option.mem_toList,Option.mem_def,picked,
    Prod.mk.injEq,Allows]
  constructor
  · rintro ⟨y,g,⟨rfl,rfl⟩,rfl⟩
    have t := (replay r y _).mpr rfl
    exact ⟨g,t,agreement _ _ _ t⟩
  · rintro ⟨g,t,rfl⟩
    exact ⟨x,g,⟨rfl,((replay ..).mp t).symm⟩,by rw [← (replay ..).mp t]; exact agreement _ _ _ t⟩

def grammar (r : Register) : Pass Input Record String where
  accepts i := 0 < i.count
  allows := Allows r
  run := generate r
  checked := certified r
  progress i := by
    rw [Alternating.has_number]
    constructor
    · rintro ⟨n,t⟩
      exact ⟨(pick i n,history r (pick i n)),_,⟨rfl,rfl,t⟩,(replay ..).mpr rfl,rfl⟩
    · rintro ⟨h,w,⟨_,_,t⟩,_⟩
      exact ⟨_,t⟩


theorem word (r : Register) (i : Input) (w : String) :
    w ∈ (grammar r).outputs i ↔ ∃ x, CellOf i x ∧ w = other r x := by
  rw [Pass.realizes]
  exact ⟨fun ⟨h,g,_,e⟩ => ⟨h.1,g,e⟩,
    fun ⟨x,g,e⟩ => ⟨(x,history r x),g,(replay ..).mpr rfl,e⟩⟩

variable {I : Type}

/-- Attach a contextual case test to an actual person and number.
Combine the permitted rows before erasing case information. -/
def governed (p : Cases.Test I) (r : Register) (ctx : I) (who : Person) (k : Nat) :=
  Cases.allCases.flatMap fun c =>
    (generate r ⟨who,c,k⟩).filter fun z =>
      p.accept (Cases.canonical ctx z.1.1.number c)

theorem governed_iff (p : Cases.Test I) (r : Register) (ctx : I) (who : Person)
    (k : Nat) (h : Record) (w : String) :
    (h,w) ∈ governed p r ctx who k ↔
    h.1.person = who ∧ Nominal.Numbered k h.1.number ∧
    p.allows (Cases.canonical ctx h.1.number h.1.row) ∧
    Replay r h.1 h.2 ∧ w = other r h.1 := by
  simp only [governed,List.mem_flatMap,List.mem_filter,certified,Allows,CellOf,p.agrees]
  constructor
  · rintro ⟨c,_,⟨⟨a,b,t⟩,g,d⟩,u⟩
    subst c
    exact ⟨a,t,u,g,d⟩
  · rintro ⟨a,t,u,g,d⟩
    exact ⟨_,Cases.all _,⟨⟨a,rfl,t⟩,g,d⟩,u⟩

theorem every (p : Cases.Test I) (r : Register) (ctx : I) (who : Person)
    (k : Nat) (n : Count) (c : Case) :
    (∃ h w, ((⟨who,c,n⟩,h),w) ∈ governed p r ctx who k) ↔
      Nominal.Numbered k n ∧ p.allows (Cases.canonical ctx n c) := by
  simp only [governed_iff]
  exact ⟨fun ⟨_,_,_,a,b,_⟩ => ⟨a,b⟩,
    fun ⟨a,b⟩ => ⟨_,_,trivial,a,b,(replay ..).mpr rfl,rfl⟩⟩

end Panini.Whole.Personal
