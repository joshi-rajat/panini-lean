import Panini.Whole.AnBoundary

/-!
# The -an contrast through pause

Assume ordinary non-day nominal stems with unchanged prefix and short
a before the final n at this point of the derivation. As in B185 there
is no member following in a compound and no address. The grammar here
licenses exactly the seven cells represented by the four Slot values.
-/

namespace Panini.Whole.An
open Batch Boundary Integration
open B063 (Case Count)

structure Request where
  stem : String
  cas : Case
  count : Nat
  day : Bool := false

def base? (x : String) : Option String :=
  match x.data.reverse with
  | 'n' :: rest => Retroflex.base? ⟨rest.reverse⟩
  | _ => none

def Base (x b : String) :=
  x.data = b.data ++ ['a','n'] ∧ b.data ≠ [] ∧
    ∀ c ∈ b.data, c ∈ Retroflex.alphabet

theorem parser (x b : String) : base? x = some b ↔ Base x b := by
  constructor
  · unfold base?
    split
    · rename_i rest e
      intro h
      obtain ⟨k,s,t⟩ := (Nominal.parse_iff _ _).mp h
      change rest.reverse = _ at k
      have eq := congrArg List.reverse e
      simp [k] at eq
      exact ⟨eq,s,t⟩
    · intro h; contradiction
  · rintro ⟨h,k,t⟩
    simp [base?,h,Nominal.parse_iff,Nominal.BaseOf,k]
    exact t

def Admits (x : Request) (b : String) (n : Count) (u : Slot) :=
  x.day = false ∧ Base x.stem b ∧ Nominal.Numbered x.count n ∧ Nominal.site x.cas n = some u

abbrev Choice := String × Count × Slot

def choose (x : Request) : Option Choice := do
  guard (!x.day)
  let b ← base? x.stem
  let n ← NumberCase.number? x.count
  guard (Nominal.acceptsNumber x.cas x.count n)
  let affix := Nominal.notationOf (Nominal.recorded x.cas n)
  guard (Certified.Feminines.inflect ⟨.stem,x.stem,x.cas,n,(x.stem,affix)⟩)
  let u ← Boundary.read affix
  guard (delete x.cas n u)
  return (b,n,u)

theorem choose_eq (x : Request) : choose x =
    if x.day then none else
      (base? x.stem).bind fun b => (NumberCase.number? x.count).bind fun n =>
        (Nominal.site x.cas n).map fun u => (b,n,u) := by
  unfold choose
  cases hd : x.day with
  | true => rfl
  | false =>
    simp only [Bool.not_false, Bool.false_eq_true, if_false,guard,ite_true,
      Option.bind_eq_bind,Option.bind_some]
    cases hb : base? x.stem with
    | none => rfl
    | some b =>
      simp
      cases hn : NumberCase.number? x.count with
      | none => rfl
      | some n =>
        have h1 := (Nominal.number_iff x.cas x.count n).mpr ((Nominal.column _ _).mp hn)
        have h2 : Certified.Feminines.inflect
            ⟨.stem,x.stem,x.cas,n,(x.stem,B063.sup x.cas n)⟩ = true :=
          (Certified.Feminines.exactSup.iff_spec _).mpr
            ⟨by simp [Certified.Feminines.Nominal],rfl⟩
        simp [h1,h2,(Nominal.recitations x.cas n).2.1,Nominal.site_iff,(deletion _ _ _).1]
        cases Nominal.site x.cas n <;> rfl

theorem choose_iff (x : Request) (b : String) (n : Count) (u : Slot) :
    choose x = some (b,n,u) ↔ Admits x b n u := by
  rw [choose_eq]
  cases h : x.day <;>
    simp [Admits,h,← parser,← Nominal.column,Option.bind_eq_some,Option.map_eq_some']
  constructor
  · rintro ⟨_,h,_,k,_,l,rfl,rfl,rfl⟩
    exact ⟨h,k,l⟩
  · rintro ⟨h,k,l⟩
    exact ⟨_,h,_,k,_,l,rfl,rfl,rfl⟩

def sound : Slot → String
  | .instrumental => "abhiḥ"
  | .sharedPlural => "abhyaḥ"
  | .sharedDual => "abhyām"
  | .locative => "asu"

def rival : Slot → String
  | .instrumental => "aiḥ"
  | .sharedPlural => "ebhyaḥ"
  | .sharedDual => "ābhyām"
  | .locative => "eṣu"

def form (obey split : Bool) (u : Slot) : List String :=
  (results obey split u).flatMap fun e => Nominal.edges e.2

theorem paused (s : Bool) (u : Slot) :
    form true s u = [sound u] ∧ form false s u = [rival u] := by
  rw [form,form,preserve,exposed]
  cases u <;> constructor <;> rfl

def derive (obey split : Bool) (x : Request) : List (Choice × String) :=
  (choose x).toList.flatMap fun q =>
    (form obey split q.2.2).map fun tail => (q,q.1 ++ tail)

theorem exact (s : Bool) (x : Request) (q : Choice) (w : String) :
    (q,w) ∈ derive true s x ↔ Admits x q.1 q.2.1 q.2.2 ∧ w = q.1 ++ sound q.2.2 := by
  rcases q with ⟨b,n,u⟩
  simp only [derive,List.mem_flatMap,Option.mem_toList,Option.mem_def,(paused _ _).1,
    List.map_singleton,List.mem_singleton,Prod.mk.injEq]
  constructor
  · rintro ⟨_,h,rfl,rfl⟩
    exact ⟨(choose_iff _ _ _ _).mp h,rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨_,(choose_iff _ _ _ _).mpr h,rfl,rfl⟩

def grammar (s : Bool) : Pass Request Choice String where
  accepts x := ∃ b n u, Admits x b n u
  allows x q w := Admits x q.1 q.2.1 q.2.2 ∧ w = q.1 ++ sound q.2.2
  run := derive true s
  checked := exact s
  progress x := by
    constructor
    · rintro ⟨b,n,u,h⟩
      exact ⟨(b,n,u),_,h,rfl⟩
    · rintro ⟨⟨b,n,u⟩,_,h,_⟩
      exact ⟨b,n,u,h⟩

-- connects: Panini.Whole.AnBoundary | Panini.Whole.Surface | different | For any admitted prefix and either site convention, ignoring the purpose of the early observer changes the final spelling after pause.
theorem different (s t : Bool) (x : Request) (b : String) (n : Count) (u : Slot)
    (h : Admits x b n u) :
    (grammar s).outputs x = [b ++ sound u] ∧
    (derive false t x).map Prod.snd = [b ++ rival u] ∧
    b ++ sound u ≠ b ++ rival u := by
  have ok := (choose_iff _ _ _ _).mpr h
  refine ⟨?_,?_,?_⟩
  · simp [Pass.outputs,grammar,derive,ok,(paused _ _).1]
  · simp [derive,ok,(paused _ _).2]
  · intro e
    have k := congrArg String.data e
    simp only [String.data_append] at k
    have ne : (sound u).data ≠ (rival u).data := by cases u <;> decide
    exact ne (List.append_inj_right k rfl)

theorem rajan :
    (grammar true).outputs ⟨"rājan",.instr,4,false⟩ = ["rājabhiḥ"] ∧
    (derive false true ⟨"rājan",.instr,4,false⟩).map Prod.snd = ["rājaiḥ"] ∧
    (grammar false).outputs ⟨"rājan",.instr,2,false⟩ = ["rājabhyām"] ∧
    (grammar true).outputs ⟨"rājan",.dat,5,false⟩ = ["rājabhyaḥ"] ∧
    (grammar false).outputs ⟨"rājan",.loc,5,false⟩ = ["rājasu"] ∧
    (grammar true).outputs ⟨"rājan",.loc,1,false⟩ = [] ∧
    (grammar true).outputs ⟨"ahan",.instr,4,true⟩ = [] ∧
    (grammar true).outputs ⟨"rāja",.instr,4,false⟩ = [] := by decide +kernel

end Panini.Whole.An
