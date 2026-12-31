import Panini.Whole.LineBound

/-!
# Membership without constructing the output language

For fixed underlying entries the width at each contact is known
before reading. Verify one segment and continue with the remaining
characters. No word breaks are required.
-/

namespace Panini.Whole.Line
open Approach

def width (xs : List String) := (xs.head?.getD "").data.length

theorem width_eq {xs : List String} {z : String} (h : Small xs) (m : z ∈ xs) :
    width xs = z.data.length := by
  cases xs with
  | nil => contradiction
  | cons a xs => exact small_width h List.mem_cons_self m

def pieces (c : Cell) (s : State) := (menu c s).map (c.entry.stem.body ++ ·)

def span (c : Cell) (s : State) := c.entry.stem.body.data.length + width (menu c s)

def read : State → List Char → Bool
  | [],w => w.isEmpty
  | c :: s,w =>
    (pieces c s).contains (String.mk (w.take (span c s))) && read s (w.drop (span c s))

theorem scan (s : State) (w : List Char) : read s w = true ↔ String.mk w ∈ texts s := by
  induction s generalizing w with
  | nil => cases w <;> simp [read,texts]
           intro h
           exact List.cons_ne_nil _ _ (congrArg String.data h)
  | cons c s ih =>
    rw [read,Bool.and_eq_true,List.contains_iff_mem,pieces,List.mem_map,ih,head]
    constructor
    · rintro ⟨⟨z,m,e⟩,u⟩
      refine ⟨z,m,_,u,?_⟩
      rw [e]
      exact String.ext (List.take_append_drop _ _).symm
    · rintro ⟨z,m,v,u,e⟩
      have eq : w = (c.entry.stem.body ++ z).data ++ v.data := congrArg String.data e
      have l : span c s = (c.entry.stem.body ++ z).data.length := by
        simp [span,width_eq (choice _ _) m]
      rw [eq,l,List.take_left,List.drop_left]
      exact ⟨⟨z,m,rfl⟩,u⟩

def pick (s : State) (i : Nat) (w : String) :=
  (edit s i).find? fun t => read t w.data

theorem picked (s : State) (i : Nat) (w : String) (t : State) :
    pick s i w = some t ↔ t ∈ edit s i ∧ w ∈ texts t := by
  constructor
  · intro h
    exact ⟨List.mem_of_find?_eq_some h,(scan ..).mp (List.find?_some (p := fun f => read f w.data) h)⟩
  · rintro ⟨k,a⟩
    cases e : pick s i w with
    | none => exact False.elim ((List.find?_eq_none.mp e) t k ((scan ..).mpr a))
    | some u =>
      have y := (scan u w.data).mp (List.find?_some (p := fun f => read f w.data) e)
      exact congrArg some (select (List.mem_of_find?_eq_some e) k y a)

end Panini.Whole.Line
