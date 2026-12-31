import Panini.Whole.AddressSentence

/-!
# The effective context has just two shapes

Discard all internal vocatives to obtain a fixed list of other words.
One internal address may be restored at its very front. Its identity
is immaterial to 8.1.19 and 8.1.55. The second word is what matters to
the exception. This gives a direct test for attainable accents.
-/

namespace Panini.Whole.Calls
open Batch Certified SentenceAccent Repetition.Finite
open B183 (Contour nighata)

def internal (x : Prior) :=
  x.description.word.vocative && x.opening == .internal

@[simp] theorem internal_iff (x : Prior) : internal x = true ↔ Relevant x := by
  simp [internal,Relevant]

def bare : List Prior → List Word
  | [] => []
  | x :: xs => if internal x then bare xs else x.description.word :: bare xs

def Visible (t : Description) (e : Bool) (xs : List Prior) (ws : List Word) :=
  ∃ vs ∈ paths t e xs, effective xs vs = ws

theorem visible_step (t : Description) (e : Bool) (x : Prior)
    (xs : List Prior) (ws : List Word) :
    Visible t e (x :: xs) ws ↔
      (test x t e true = true ∧ ∃ us, Visible t false xs us ∧ ws = x.description.word :: us) ∨
      (test x t e false = true ∧ Visible t e xs ws) := by
  simp only [Visible,step,List.mem_append,Stack.extended]
  constructor
  · rintro ⟨vs,(⟨a,ts,b,rfl⟩ | ⟨a,ts,b,rfl⟩),rfl⟩
    · exact .inl ⟨a,_,⟨ts,b,rfl⟩,by rw [effective]; rfl⟩
    · exact .inr ⟨a,ts,b,by rw [effective]; rfl⟩
  · rintro (⟨a,_,⟨ts,b,rfl⟩,rfl⟩ | ⟨a,ts,b,rfl⟩)
    · exact ⟨_,.inl ⟨a,_,b,rfl⟩,by rw [effective]; rfl⟩
    · exact ⟨_,.inr ⟨a,_,b,rfl⟩,by rw [effective]; rfl⟩

theorem forced (t : Description) (xs : List Prior) (ws : List Word) :
    Visible t false xs ws ↔ ws = bare xs := by
  induction xs generalizing ws with
  | nil => simp [Visible,paths,effective,bare,eq_comm]
  | cons x xs ih =>
    rw [visible_step,bare]
    by_cases a : Relevant x <;> simp [test_iff,Licensed,a,ih]

/-- The first component licenses the bare list. The second licenses
one additional address in front. The first ordinary word ends the scan. -/
def possibilities (t : Description) : List Prior → Bool × Bool
  | [] => (true,false)
  | x :: xs =>
    if internal x then
      if test x t true false then
        let r := possibilities t xs
        (r.1,test x t true true || r.2)
      else (false,true)
    else (true,false)

def Shape (t : Description) (xs : List Prior) (ws : List Word) :=
  ((possibilities t xs).1 = true ∧ ws = bare xs) ∨
  ((possibilities t xs).2 = true ∧ ∃ w, ws = w :: bare xs ∧ w.vocative = true)

/-- Identity can constrain the first word of the second shape. -/
theorem shapes {t : Description} {xs : List Prior} {ws : List Word}
    (j : Visible t true xs ws) : Shape t xs ws := by
  induction xs with
  | nil =>
    simp [Visible,paths,effective] at j
    exact .inl ⟨rfl,j⟩
  | cons x xs ih =>
    rw [visible_step] at j
    simp only [Shape,possibilities,bare]
    by_cases a : internal x = true
    · rw [if_pos a,if_pos a]
      rcases j with ⟨h,u,g,rfl⟩ | ⟨h,g⟩
      · refine .inr ⟨?_,_,congrArg _ ((forced ..).mp g),((internal_iff x).mp a).1⟩
        split <;> simp [h]
      · rw [if_pos h]
        exact (ih g).imp id (fun ⟨k,e⟩ => ⟨by simp [k],e⟩)
    · have y := mt (internal_iff x).mpr a
      rw [if_neg a,if_neg a]
      rcases j with ⟨_,u,g,rfl⟩ | ⟨h,_⟩
      · exact .inl ⟨rfl,congrArg _ ((forced ..).mp g)⟩
      · simp [test_iff,Licensed,y] at h


theorem attain (t : Description) (xs : List Prior) :
    ((possibilities t xs).1 = true → Visible t true xs (bare xs)) ∧
    ((possibilities t xs).2 = true → ∃ w, Visible t true xs (w :: bare xs)) := by
  induction xs with
  | nil => simp [possibilities,Visible,bare,effective,paths]
  | cons x xs ih =>
    simp only [possibilities,bare]
    by_cases a : internal x = true
    · rw [if_pos a,if_pos a]
      have k (h : test x t true true = true) :
          Visible t true (x :: xs) (x.description.word :: bare xs) :=
        (visible_step ..).mpr (.inl ⟨h,_,(forced ..).mpr rfl,rfl⟩)
      split
      · rename_i d
        refine ⟨fun h => (visible_step ..).mpr (.inr ⟨d,ih.1 h⟩),?_⟩
        intro h
        rcases Bool.or_eq_true_iff.mp h with b|b
        · exact ⟨_,k b⟩
        · obtain ⟨w,g⟩ := ih.2 b
          exact ⟨w,(visible_step ..).mpr (.inr ⟨d,g⟩)⟩
      · rename_i d
        exact ⟨by simp,fun _ => ⟨_,k ((alternatives x t true).1.resolve_right d)⟩⟩
    · rw [if_neg a,if_neg a]
      have y := mt (internal_iff x).mpr a
      exact ⟨fun _ => (visible_step ..).mpr (.inl ⟨by simp [test_iff,Licensed,y],
          _,(forced ..).mpr rfl,rfl⟩),by simp⟩

theorem possible (t : Description) (xs : List Prior) :
    (possibilities t xs).1 = true ∨ (possibilities t xs).2 = true := by
  obtain ⟨vs,h⟩ := progress t xs
  have u := shapes (t := t) (xs := xs)
    (ws := effective xs vs) ⟨vs,(exhaustive t [] xs vs).mpr h,rfl⟩
  exact u.imp And.left And.left

/-- A mandatory restored address can replace an optional one.
Two histories alone therefore need not imply two shapes. -/
theorem two_iff (t : Description) (xs : List Prior) :
    ((possibilities t xs).1 = true ∧ (possibilities t xs).2 = true) ↔
    ((possibilities t xs).1 = true ∧ 1 < (paths t true xs).length) := by
  rw [count]
  induction xs with
  | nil => simp [possibilities,opportunities]
  | cons x xs ih =>
    rw [possibilities,opportunities]
    by_cases a : internal x = true
    · rw [if_pos a]
      by_cases b : test x t true false = true
      · rw [if_pos b,if_pos b]
        cases test x t true true <;> simp_all
      · simp [b]
    · have y := mt (internal_iff x).mpr a
      have j : test x t true false ≠ true := by simp [test_iff,Licensed,y]
      rw [if_neg a,if_neg j]
      simp

end Panini.Whole.Calls
