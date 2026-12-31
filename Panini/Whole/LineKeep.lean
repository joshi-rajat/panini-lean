import Panini.Whole.LineLanguage

/-!
# For any chosen site, exactly one next state preserves a given target

The new spelling is determined by the target, since the alternatives
at one position have the same length. The argument also works after
some other positions have already been settled.
-/

namespace Panini.Whole.Line
open Approach

theorem keep {s : State} {w : String} {i : Nat} (p : i ∈ pending s) (k : w ∈ texts s) :
    ∃ t ∈ edit s i, w ∈ texts t := by
  induction s generalizing w i with
  | nil => simp [pending] at p
  | cons c s ih =>
    obtain ⟨z,m,v,u,rfl⟩ := (head ..).mp k
    cases i with
    | zero =>
      have y := (zero ..).mp p
      have q : c.result = none := by simpa using y
      have r : z ∈ changes s := by simpa [menu,q,changed] using m
      rw [edit,if_pos y]
      exact ⟨_,List.mem_map_of_mem r,(head ..).mpr ⟨_,List.mem_singleton.mpr rfl,v,u,rfl⟩⟩
    | succ i =>
      obtain ⟨t,j,a⟩ := ih ((successor ..).mp p) u
      rw [edit]
      exact ⟨_,List.mem_map_of_mem j,(head ..).mpr ⟨z,by rwa [stable j],v,a,rfl⟩⟩

theorem select {s t u : State} {w : String} {i : Nat}
    (p : t ∈ edit s i) (q : u ∈ edit s i) (a : w ∈ texts t) (b : w ∈ texts u) :
    t = u := by
  induction s generalizing t u w i with
  | nil => simp [edit] at p
  | cons c s ih =>
    cases i with
    | zero =>
      rw [edit] at p q
      split at p
      · rename_i k
        rw [if_pos k] at q
        obtain ⟨z,m,rfl⟩ := List.mem_map.mp p
        obtain ⟨y,n,rfl⟩ := List.mem_map.mp q
        obtain ⟨x,h,_,_,e⟩ := (head ..).mp a
        obtain ⟨r,j,_,_,f⟩ := (head ..).mp b
        have l : x = z := List.mem_singleton.mp h
        have g : r = y := List.mem_singleton.mp j
        rw [l] at e
        rw [g] at f
        rw [changed] at m n
        rw [(recover (size s) m n (e.symm.trans f)).1]
      · contradiction
    | succ i =>
      rw [edit] at p q
      obtain ⟨t,k,rfl⟩ := List.mem_map.mp p
      obtain ⟨u,l,rfl⟩ := List.mem_map.mp q
      obtain ⟨_,m,v,h,e⟩ := (head ..).mp a
      obtain ⟨_,n,r,j,f⟩ := (head ..).mp b
      rw [stable k] at m
      rw [stable l] at n
      have g := (recover (choice c s) m n (e.symm.trans f)).2
      subst r
      exact congrArg (c :: ·) (ih k l h j)

theorem descent {s : State} {i : Nat} (h : i ∈ pending s) (w : String) :
    w ∈ texts s ↔ ∃ t ∈ edit s i, w ∈ texts t :=
  ⟨keep h,fun ⟨_,e,k⟩ => step e k⟩

end Panini.Whole.Line
