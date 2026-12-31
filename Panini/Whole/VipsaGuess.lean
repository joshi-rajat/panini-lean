import Panini.Whole.VipsaSpacing

/-!
# One candidate per pair of possible widths

For each slot try the shorter cut if a haś sound follows and
otherwise the longer cut. No dictionary, keys or pitch track
are needed for this part of the inverse.
-/

namespace Panini.Whole.Vipsa
open Nominal

def choose (w : String) (i : Nat) :=
  let short := 2 * (i+1)
  if (restOnset w short).isSome then short else short+1

theorem chosen {s w} (a : Cut s w) : choose w (slot s) = s.data.length := by
  have k := (lengths a).1
  have j : 2 * (slot s + 1) = s.data.length ∨
      2 * (slot s + 1) = s.data.length - 1 := by unfold slot; omega
  unfold choose
  dsimp only
  rcases j with h|h
  · rw [h,starts a]
    rfl
  · rw [h,ends a]
    change s.data.length - 1 + 1 = _
    omega

def guess (w : String) (i : Nat) : String × String :=
  let n := choose w i
  (String.mk (w.data.take (n-1) ++ ['a']),String.mk (w.data.drop (n+n)).dropLast)

theorem guessed {s t b d} (a : BaseOf s b) (f : BaseOf t d) (j : Near.Soft s) :
    guess (display b d) (slot s) = (s,t) := by
  have h : Cut s (display b d) := ⟨b,d,a,f.2.1,j,rfl⟩
  have n : ((b ++ "o") ++ (b ++ "o")).data.length = s.data.length + s.data.length := by
    simp [String.data_append,a.1]; omega
  simp only [guess,chosen h,Prod.mk.injEq]
  constructor
  · apply String.ext
    simp [display,String.data_append,a.1,List.append_assoc,List.take_left]
  · rw [display,← String.append_assoc,String.data_append,List.drop_left' n]
    apply String.ext
    change (d ++ "aḥ").data.dropLast = _
    rw [String.data_append,f.1]
    rw [show "aḥ".data = ['a'] ++ ['ḥ'] from rfl,← List.append_assoc,List.dropLast_concat]

end Panini.Whole.Vipsa
