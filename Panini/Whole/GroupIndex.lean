import Panini.Whole.GroupRead

/-!
# Indexing the groupings without constructing them all

Build one count for each suffix. At each decision there are two
consecutive ranges of ranks. Skip the entire first range when
the requested rank belongs to the second.
-/

namespace Panini.Whole.Group
open Bhuj

def sizes : List Act → List Nat
  | [] => [1]
  | [_] => [1,1]
  | a :: b :: l =>
    let tail := sizes (b :: l)
    (tail.headD 0 + if a = b then tail[1]?.getD 0 else 0) :: tail

theorem sizeHead (l : List Act) : (sizes l).headD 0 = ways l ∧
    (∀ a r, l = a :: r → sizes l = ways l :: sizes r) := by
  induction l using split.induct with
  | case1 => exact ⟨rfl,by simp⟩
  | case2 a =>
    refine ⟨rfl,?_⟩
    rintro _ _ h
    cases h
    rfl
  | case3 a b l ih jh =>
    have e : (sizes (b :: l))[1]?.getD 0 = ways l := by
      rw [ih.2 b l rfl]
      have m : (sizes l)[0]?.getD 0 = (sizes l).headD 0 := by cases sizes l <;> rfl
      exact m.trans jh.1
    have g : sizes (a :: b :: l) = ways (a :: b :: l) :: sizes (b :: l) := by
      rw [sizes,ih.1,e,step]
    refine ⟨by rw [g]; rfl,?_⟩
    rintro _ _ h
    cases h
    exact g

theorem size_cons (a : Act) (l : List Act) :
    sizes (a :: l) = ways (a :: l) :: sizes l := (sizeHead _).2 a l rfl

def retrieve : List Act → List Nat → Nat → Option (List Part)
  | [],_,i => if i = 0 then some [] else none
  | [a],_,i => if i = 0 then some [⟨a,0⟩] else none
  | a :: b :: l,_ :: n :: ns,i =>
    if i < n then (retrieve (b :: l) (n :: ns) i).map (one a)
    else if a = b then (retrieve l ns (i-n)).map (two a)
    else none
  | _,_,_ => none

theorem indexed (as : List Act) (i : Nat) :
    retrieve as (sizes as) i = (split as)[i]? := by
  induction as using split.induct generalizing i with
  | case1 | case2 => cases i <;> rfl
  | case3 a b l ih jh =>
    rw [size_cons,size_cons,retrieve,split]
    have n : ((split (b :: l)).map (one a)).length = ways (b :: l) := by
      rw [List.length_map,(number _).2.2]
    split
    · rename_i g
      rw [List.getElem?_append_left (by omega),List.getElem?_map,← size_cons,ih]
    · rename_i g
      rw [List.getElem?_append_right (by omega),n]
      split
      · rw [List.getElem?_map,jh]
      · simp

def get (w : String) (i : Nat) :=
  (parse w.data).bind fun l => retrieve l (sizes l) i

def amount (w : String) :=
  ((parse w.data).map ways).getD 0

theorem access (w : String) (i : Nat) : get w i = (recover w)[i]? := by
  unfold get recover
  cases parse w.data <;> simp [indexed]

theorem amount_ok (w : String) :
    (recover w).Nodup ∧ (recover w).length = amount w := by
  unfold recover amount
  cases parse w.data with
  | none => simp
  | some as => simpa using (number as).2

theorem complete (w : String) (ps : List Part) :
    Full w ps ↔ ∃ i, i < amount w ∧ get w i = some ps ∧ ∀ j, get w j = some ps → j = i := by
  simp only [access,← sound_complete,← (amount_ok w).2,List.mem_iff_getElem?]
  constructor
  · rintro ⟨i,g⟩
    have v := (List.getElem?_eq_some_iff.mp g).choose
    exact ⟨i,v,g,fun j k => (List.getElem?_inj v (amount_ok w).1 (g.trans k.symm)).symm⟩
  · exact fun ⟨i,_,h,_⟩ => ⟨i,h⟩

end Panini.Whole.Group
