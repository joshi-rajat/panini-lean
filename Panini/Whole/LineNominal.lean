import Panini.Whole.LineReplay

/-!
# Feed each position from the nominal system

The inputs are segmented bodies of proposed ordinary masculine
short-a stems. We supply the singular and intrinsic content only.
Run the inflection including case selection and confirm the entire
tail before scheduling any cross-word changes.
-/

namespace Panini.Whole.Line
open Approach

def raw (s : Stem) : Nominal.Tail := ⟨s.body,"as"⟩

def inflect (a : Bool) (s : Stem) :=
  (Vipsa.plain.before a).outputs (Vipsa.one s.word)

theorem tail (a : Bool) (s : Stem) : inflect a s = [raw s] :=
  Vipsa.subject a _ _ (base s)

theorem licensed (a : Bool) (s : Stem) :
    ∃ t, (t,raw s) ∈ (Vipsa.plain.before a).run (Vipsa.one s.word) ∧
      t.1 = (.nom,.sg) ∧ t.2.2.2.1.suffix = "su" := by
  have j : raw s ∈ inflect a s := by rw [tail]; exact List.mem_cons_self
  obtain ⟨t,m,_⟩ := List.mem_map.mp j
  rename_i e
  have k : (t.1,raw s) ∈ (Vipsa.plain.before a).run (Vipsa.one s.word) := by rw [← e]; exact m
  have v := Vipsa.singular ((Vipsa.plain.before_iff ..).mp k)
  exact ⟨_,k,v.1,v.2.1⟩

def prepare (a : Bool) : List Stem → Option (List Entry)
  | [] => some []
  | s :: ss =>
    if c : Consonant s then
      if inflect a s == [raw s] then (prepare a ss).map (⟨s,c⟩ :: ·) else none
    else none

theorem prepared (a : Bool) (xs : List Stem) (es : List Entry) :
    prepare a xs = some es ↔ es.map Entry.stem = xs := by
  induction xs generalizing es with
  | nil => simp only [prepare,Option.some.injEq,List.map_eq_nil_iff]; exact eq_comm
  | cons s xs ih =>
    simp only [prepare,tail,beq_self_eq_true,if_true]
    constructor
    · intro h
      split at h
      · obtain ⟨ys,k,rfl⟩ := Option.map_eq_some'.mp h
        rw [List.map_cons,(ih _).mp k]
      · contradiction
    · cases es with
      | nil => simp
      | cons e es =>
        simp only [List.map_cons,List.cons.injEq]
        rintro ⟨rfl,k⟩
        rw [dif_pos e.onset,(ih _).mpr k]
        rfl

theorem admissible (a : Bool) (xs : List Stem) :
    (prepare a xs).isSome = true ↔ ∀ s ∈ xs, Consonant s := by
  induction xs with
  | nil => simp [prepare]
  | cons s xs ih =>
    by_cases h : Consonant s <;> simp [prepare,h,tail,ih]

end Panini.Whole.Line
