import Panini.Whole.AgendaState

/-!
# A single edit at an arbitrary pending position

The local program actually attempts the suffix, copying and sounds.
No enumeration of complete histories enters a move.
-/

namespace Panini.Whole.Agenda
open Bhuj (Main Block Choice Next Trial)

def offers (x : Main) (b : Block) (e : Next) : List Record :=
  Bhuj.all.filterMap fun c => (Bhuj.propose x b e c).map (c,·)

theorem offered (x : Main) (b : Block) (e : Next) (c : Choice) (ys : List String) :
    (c,ys) ∈ offers x b e ↔ Trial x b e c ys := by
  rw [Bhuj.trial,offers,List.mem_filterMap]
  simp only [Bhuj.anyChoice,true_and,Bhuj.proposal]
  constructor
  · rintro ⟨k,g⟩
    split at g
    · rename_i r
      cases g
      exact ⟨((Bhuj.selection ..).mp r).1,(Bhuj.menu ..).mpr ((Bhuj.selection ..).mp r).2,rfl⟩
    · contradiction
  · rintro ⟨a,m,rfl⟩
    exact ⟨c,by rw [if_pos ((Bhuj.selection ..).mpr ⟨a,(Bhuj.menu ..).mp m⟩)]; rfl⟩

def edits (x : Main) : State → Nat → List State
  | [],_ => []
  | (_,some _) :: _,0 => []
  | (b,none) :: s,0 =>
    (observe s).toList.flatMap fun e =>
      (offers x b e).map fun y => (b,some y) :: s
  | a :: s,i+1 => (edits x s i).map (a :: ·)

def Pending : State → Nat → Prop
  | [],_ => False
  | (_,r) :: _,0 => r = none
  | _ :: s,i+1 => Pending s i

def rank : State → Nat
  | [] => 0
  | (_,r) :: s => (if r.isSome then 0 else 1) + rank s

theorem now (x : Main) (b : Block) (s t : State) :
    t ∈ edits x ((b,none) :: s) 0 ↔
      ∃ e c ys, observe s = some e ∧ Trial x b e c ys ∧ t = (b,some (c,ys)) :: s := by
  simp only [edits,List.mem_flatMap,Option.mem_toList,Option.mem_def,List.mem_map,Prod.exists,offered]
  constructor
  · rintro ⟨e,h,c,ys,g,rfl⟩
    exact ⟨e,c,ys,h,g,rfl⟩
  · rintro ⟨e,c,ys,h,g,rfl⟩
    exact ⟨e,h,c,ys,g,rfl⟩

theorem change {x : Main} {s t : State} {i : Nat} (m : t ∈ edits x s i) :
    Pending s i ∧ blocks s = blocks t ∧ rank s = rank t + 1 := by
  induction s generalizing t i with
  | nil => simp [edits] at m
  | cons a s ih =>
    rcases a with ⟨b,r⟩
    cases i with
    | zero =>
      cases r with
      | some => simp [edits] at m
      | none =>
        obtain ⟨_,_,_,_,_,rfl⟩ := (now ..).mp m
        simp [Pending,blocks,rank,Nat.add_comm]
    | succ i =>
      rw [edits] at m
      obtain ⟨z,u,rfl⟩ := List.mem_map.mp m
      obtain ⟨p,e,k⟩ := ih u
      exact ⟨p,congrArg (b :: ·) e,by rw [rank,rank,k,Nat.add_assoc]⟩

theorem keep {x : Main} {s : State} {i : Nat} {cs : List Choice}
    (p : Pending s i) (h : Solves x s cs) : ∃ t ∈ edits x s i, Solves x t cs := by
  induction s generalizing i cs with
  | nil => contradiction
  | cons a s ih =>
    rcases a with ⟨b,r⟩
    cases cs with
    | nil => contradiction
    | cons c cs =>
      obtain ⟨⟨ys,d,f⟩,u⟩ := h
      cases i with
      | zero =>
        have j : r = none := p
        subst r
        exact ⟨_,(now ..).mpr ⟨_,c,ys,predicts ⟨cs,u⟩,d,rfl⟩,⟨ys,d,.inr rfl⟩,u⟩
      | succ i =>
        obtain ⟨t,m,q⟩ := ih p u
        rw [(change m).2.1] at d
        rw [edits]
        exact ⟨(b,r)::t,List.mem_map.mpr ⟨_,m,rfl⟩,⟨ys,d,f⟩,q⟩

theorem back {x : Main} {s t : State} {i : Nat} {cs : List Choice}
    (m : t ∈ edits x s i) (h : Solves x t cs) : Solves x s cs := by
  induction s generalizing i t cs with
  | nil => simp [edits] at m
  | cons a s ih =>
    rcases a with ⟨b,r⟩
    cases i with
    | zero =>
      cases r with
      | some => simp [edits] at m
      | none =>
        obtain ⟨_,_,_,_,_,rfl⟩ := (now ..).mp m
        cases cs with
        | nil => contradiction
        | cons =>
          obtain ⟨⟨ys,d,_⟩,u⟩ := h
          exact ⟨⟨ys,d,.inl rfl⟩,u⟩
    | succ i =>
      rw [edits] at m
      obtain ⟨z,u,rfl⟩ := List.mem_map.mp m
      cases cs with
      | nil => contradiction
      | cons =>
        obtain ⟨⟨ys,d,f⟩,q⟩ := h
        rw [← (change u).2.1] at d
        exact ⟨⟨ys,d,f⟩,ih u q⟩

end Panini.Whole.Agenda
