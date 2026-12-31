import Panini.Whole.LineIndex

/-!
# When progress leaves no mark on the printed line

An open site displays as. An actual application can give as again.
The result is a settled site even then. This rules out using
equality of successive spellings as a stopping test.
-/

namespace Panini.Whole.Line
open Approach Batch

def invisible : State → Prop
  | [] => False
  | c :: _ =>
    cluster c.entry.stem = false ∧
      c.entry.stem.first ∈ [B126.Phone.p .s,.p .t,.p .th]

theorem retains (s : State) : "as" ∈ changes s ↔ invisible s := by
  rw [changed]
  cases s with
  | nil => change "as" ∈ ["aḥ"] ↔ False; decide
  | cons c s =>
    rw [invisible,predict,table]
    generalize cluster c.entry.stem = b
    cases c.entry.stem.first with
    | p x => cases x <;> cases b <;> decide
    | _ => cases b <;> decide

def Silent (s : State) (i : Nat) := i ∈ pending s ∧ invisible (s.drop (i+1))

theorem equal_edge (b x y t : String) :
    b ++ x ++ t = b ++ y ++ t ↔ x = y := by
  constructor
  · intro h
    have e := congrArg String.data h
    simp only [String.data_append] at e
    exact String.ext (List.append_cancel_left (List.append_cancel_right e))
  · rintro rfl; rfl

theorem silent (s : State) (i : Nat) :
    (∃ t ∈ edit s i, display t = display s) ↔ Silent s i := by
  induction s generalizing i with
  | nil => simp [Silent,pending,edit]
  | cons c s ih =>
    cases i with
    | zero =>
      rw [Silent,zero,edit]
      cases h : c.result with
      | some z => simp
      | none =>
        constructor
        · rintro ⟨t,p,k⟩
          obtain ⟨z,m,rfl⟩ := List.mem_map.mp p
          rw [display,display,h] at k
          have e : z = "as" := (equal_edge ..).mp k
          subst z
          exact ⟨rfl,(retains _).mp m⟩
        · rintro ⟨_,m⟩
          exact ⟨_,List.mem_map_of_mem ((retains s).mpr m),by rw [display,display,h]; rfl⟩
    | succ i =>
      rw [Silent,successor,List.drop_succ_cons,edit]
      change _ ↔ Silent s i
      rw [← ih]
      constructor
      · rintro ⟨_,p,e⟩
        obtain ⟨t,h,rfl⟩ := List.mem_map.mp p
        rw [display,display] at e
        have j := congrArg String.data e
        simp only [String.data_append,List.append_assoc] at j
        exact ⟨t,h,String.ext (List.append_cancel_left (List.append_cancel_left j))⟩
      · rintro ⟨t,h,e⟩
        exact ⟨_,List.mem_map_of_mem h,by rw [display,display,e]⟩

end Panini.Whole.Line
