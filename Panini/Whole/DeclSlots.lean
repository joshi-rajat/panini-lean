import Panini.Whole.DeclState

/-!
# One extra test per position of a segmentation

The caller provides a list of slots, each consumed by one label. Each
test sees the same initial flag as the underlying machine. The finite
state stores only the number of slots consumed alongside the original
state, so neither equality nor a finite enumeration is needed on slots.
Running out of slots early and leaving slots unused both reject.
-/

namespace Panini.Whole.DeclSlots

open DeclState (Machine allows)
variable {α σ β : Type}

def Match (test : β → Bool → α → Bool) : Bool → List β → List α → Prop
  | _, [], [] => True
  | first, b :: bs, x :: xs => test b first x = true ∧ Match test false bs xs
  | _, _, _ => False

variable (a : Machine α σ) (test : β → Bool → α → Bool)

def machine (bs : List β) : Machine α (σ × Fin (bs.length + 1)) where
  states := a.states.flatMap fun s => List.ofFn fun i : Fin (bs.length + 1) => (s,i)
  covers := by
    rintro ⟨s,i⟩
    exact List.mem_flatMap.mpr ⟨s,a.covers s,List.mem_ofFn.mpr ⟨i,rfl⟩⟩
  step p first x :=
    if h : p.2.val < bs.length then
      if test bs[p.2.val] first x then
        (a.step p.1 first x).map fun t => (t,⟨p.2.val + 1,Nat.succ_lt_succ h⟩)
      else none
    else none
  accept p := a.accept p.1 && p.2.val == bs.length

/-- Starting at position i checks exactly the slots remaining after i. -/
theorem remaining (s : σ) (bs : List β) (i : Fin (bs.length + 1))
    (first : Bool) (xs : List α) :
    allows (machine a test bs) (s,i) first xs = true ↔
      allows a s first xs = true ∧ Match test first (bs.drop i.val) xs := by
  induction xs generalizing s first i with
  | nil =>
    by_cases h : i.val < bs.length
    · rw [List.drop_eq_getElem_cons h]
      simp [allows,machine,Match,Nat.ne_of_lt h]
    · have e : i.val = bs.length := by omega
      simp [allows,machine,Match,e]
  | cons x xs ih =>
    by_cases h : i.val < bs.length
    · rw [List.drop_eq_getElem_cons h,Match]
      cases ht : test bs[i.val] first x <;> cases hs : a.step s first x <;>
        simp [allows,machine,h,ht,hs,-List.ofFn_succ]
      exact ih _ ⟨i.val + 1,Nat.succ_lt_succ h⟩ false
    · have e : i.val = bs.length := by omega
      simp [allows,machine,e,Match]

theorem exact (s : σ) (bs : List β) (first : Bool) (xs : List α) :
    allows (machine a test bs) (s,0) first xs = true ↔
      allows a s first xs = true ∧ Match test first bs xs := by
  simpa using remaining a test s bs 0 first xs

theorem Match.length {test : β → Bool → α → Bool} {first : Bool} {bs : List β}
    {xs : List α} (h : Match test first bs xs) : bs.length = xs.length := by
  induction bs generalizing first xs with
  | nil => cases xs <;> simp_all [Match]
  | cons b bs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs => exact congrArg Nat.succ (ih h.2)

/-- A compatible segmentation exists exactly when the constrained
count is positive. -/
theorem positive [DecidableEq σ] (scan : Bool → String → List α)
    (s : σ) (bs : List β) (first : Bool) (cs : List Char) :
    0 < DeclState.count scan (machine a test bs) (s,0) first cs ↔
      ∃ xs, DeclChart.Segment scan first xs cs ∧
        allows a s first xs = true ∧ Match test first bs xs := by
  simp only [DeclState.exact,List.length_pos_iff_exists_mem,List.mem_filter,
    DeclChart.complete,exact]

/-- Track whether any span is marked. The optional slots independently
prescribe the first flag and the mark on the corresponding span. -/
private def marked : Machine Bool Bool where
  states := [false,true]
  covers s := by cases s <;> simp
  step s _ x := some (s || x)
  accept := id

private def check : Option (Bool × Bool) → Bool → Bool → Bool
  | none,_,_ => true
  | some (f,b),first,x => f == first && b == x

example :
    let a := machine marked check [some (true,false),none]
    allows a (false,0) true [false,true] = true ∧
    allows a (true,0) true [false] = false ∧
    allows a (false,0) true [false,true,false] = false ∧
    allows a (false,0) true [false,false] = false ∧
    allows a (false,0) false [false,true] = false ∧
    DeclState.count (fun _ _ => [false,true]) a (false,0) true "abc".data = 2 := by
  decide +kernel

end Panini.Whole.DeclSlots
