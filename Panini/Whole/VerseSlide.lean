import Panini.Whole.VerseCollision

/-!
# When the scan-unit boundaries are erased

All four particle codes have a first letter different from
every later letter. No nonempty proper part of one can slide
from its left end to its right end without changing the text.
-/

namespace Panini.Whole.Verse
open Batch Certified Repetition

abbrev Code := List Char

def code (p : Particle) := (key p).data

theorem nonempty (p : Particle) : 0 < (code p).length := by
  cases p <;> decide

theorem unique_initial (p : Particle) (i : Nat)
    (h : (code p)[i]? = (code p)[0]?) : i = 0 := by
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => cases p <;> contradiction
    | succ i =>
      cases i with
      | zero => cases p <;> contradiction
      | succ i =>
        have k : (code p).length ≤ i+1+1+1 :=
          Nat.le_trans (by cases p <;> decide : (code p).length ≤ 3) (by omega)
        rw [List.getElem?_eq_none k] at h
        cases p <;> contradiction

theorem in_front (p : Particle) (g : Code) (v : g ≠ [])
    (e : code p ++ g = g ++ code p) : code p <+: g := by
  have k : (code p).length ≤ g.length := by
    apply Nat.le_of_not_gt
    intro t
    have j := congrArg (fun s => s[g.length]?) e
    simp only [List.getElem?_append_left t,List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self] at j
    exact v (List.length_eq_zero_iff.mp (unique_initial p _ j))
  exact List.prefix_of_prefix_length_le ⟨g,rfl⟩ ⟨code p,e.symm⟩ k

def copies (p : Particle) (n : Nat) := (List.replicate n (code p)).flatten

theorem multiples (p : Particle) (g : Code) (e : code p ++ g = g ++ code p) :
    ∃ n, g = copies p n := by
  by_cases h : g = []
  · exact ⟨0,h⟩
  obtain ⟨r,u⟩ := in_front p g h e
  have k : r.length < g.length := by
    have x := nonempty p
    rw [← u,List.length_append]
    omega
  rw [← u,List.append_assoc] at e
  obtain ⟨n,y⟩ := multiples p r (List.append_cancel_left e)
  exact ⟨n+1,by rw [← u,y]; simp [copies,List.replicate_succ]⟩
termination_by g.length

theorem slides (p : Particle) (g : Code) :
    code p ++ g = g ++ code p ↔ ∃ n, g = copies p n := by
  refine ⟨multiples p g,?_⟩
  rintro ⟨n,rfl⟩
  have left : copies p (n+1) = code p ++ copies p n := by simp [copies,List.replicate_succ]
  have right : copies p (n+1) = copies p n ++ code p := by
    simp [copies,List.replicate_succ']
  exact left.symm.trans right

end Panini.Whole.Verse
