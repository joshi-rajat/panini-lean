import Panini.Whole.LineEdit

/-!
# The comparison language for any partial line

Read the next stem from the immutable entries. A settled site
contributes only its own spelling. An unsettled site contributes
the separate contact table, including the single pause ending.
-/

namespace Panini.Whole.Line
open Approach

def menu (c : Cell) (s : State) :=
  match c.result with
  | some z => [z]
  | none => predict s

def texts : State → List String
  | [] => [""]
  | c :: s => prepend c.entry.stem.body (menu c s) (texts s)

def display : State → String
  | [] => ""
  | c :: s => c.entry.stem.body ++ c.result.getD "as" ++ display s

theorem choice (c : Cell) (s : State) : Small (menu c s) := by
  unfold menu
  split
  · exact .inl ⟨_,rfl⟩
  · exact size s

theorem distinct (s : State) : (texts s).Nodup := by
  induction s with
  | nil => simp [texts]
  | cons c s ih => exact Approach.distinct _ (choice c s) ih

theorem stable {s t : State} {i : Nat} (h : t ∈ edit s i) (c : Cell) :
    menu c t = menu c s := by
  have k := entries h
  have e : predict t = predict s := by
    cases t <;> cases s <;> simp [predict] at k ⊢
    rw [k.1]
  simp only [menu,e]

theorem finish (s : State) (h : pending s = []) : texts s = [display s] := by
  induction s with
  | nil => rfl
  | cons c s ih =>
    cases e : c.result with
    | none => simp [pending,e] at h
    | some z =>
      have k : pending s = [] := by simpa [pending,e] using h
      simp [texts,display,menu,e,prepend,ih k]

theorem head (c : Cell) (s : State) (w : String) :
    w ∈ texts (c :: s) ↔ ∃ z ∈ menu c s, ∃ v ∈ texts s, w = c.entry.stem.body ++ z ++ v := by
  simp [texts,prepend,List.mem_flatMap,List.mem_map,eq_comm]

theorem step {s t : State} {i : Nat} (h : t ∈ edit s i) :
    texts t ⊆ texts s := by
  induction s generalizing t i with
  | nil => simp [edit] at h
  | cons c s ih =>
    intro w p
    cases i with
    | zero =>
      rw [edit] at h
      split at h
      · rename_i k
        obtain ⟨z,y,rfl⟩ := List.mem_map.mp h
        obtain ⟨u,m,v,n,rfl⟩ := (head ..).mp p
        have e : u = z := List.mem_singleton.mp m
        have f : c.result = none := by simpa using k
        exact (head ..).mpr ⟨_,by simpa [menu,f,e,← changed] using y,v,n,rfl⟩
      · contradiction
    | succ i =>
      rw [edit] at h
      obtain ⟨t,k,rfl⟩ := List.mem_map.mp h
      obtain ⟨u,m,v,n,rfl⟩ := (head ..).mp p
      rw [stable k] at m
      exact (head ..).mpr ⟨_,m,_,ih k n,rfl⟩

end Panini.Whole.Line
