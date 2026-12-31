import Panini.Whole.StreamCutCount

/-!
# When can a dictionary force a boundary?

Merging two well-formed clauses always moves an entire final span
and the next subject into the reconstructed object base. Count Unicode
characters in the project's precomposed alphabet. A dictionary can
exclude such bases by shape, by length, or by both.
-/

namespace Panini.Whole.StreamCut
open Liquid

def fuse (a b : Reading) : Reading :=
  ⟨a.item, a.base ++ span a.cue a.labial a.glide ++ b.item.expected ++ b.base,
   b.cue,b.labial,b.glide⟩

theorem fused (a b : Reading) : render (fuse a b) = render a ++ render b := by
  simp [fuse,render,String.append_assoc]

theorem licensed_iff (s : Text) : Licensed s ↔ ∃ r, parse (String.mk s) = some r := by
  rw [← read,accepts,Option.isSome_iff_exists]

theorem recover_merge {u v : Text} {a b r : Reading}
    (l : parse (String.mk u) = some a) (h : parse (String.mk v) = some b)
    (p : parse (String.mk (u ++ v)) = some r) : r = fuse a b := by
  apply Liquid.unique
  rw [fused,← ((parse_iff ..).mp l).2,← ((parse_iff ..).mp h).2,
      ← ((parse_iff ..).mp p).2]
  rfl

def Atomic (s : Text) :=
  ∀ u v : Text, s = u ++ v → Licensed u → Licensed v → False

def Safe (b : String) := ∀ a c : Reading, Valid a.base → Valid c.base → b ≠ (fuse a c).base

theorem atomic {s : Text} {r : Reading} (g : parse (String.mk s) = some r) (h : Safe r.base) :
    Atomic s := by
  rintro u v rfl k j
  obtain ⟨a,l⟩ := (licensed_iff _).mp k
  obtain ⟨b,p⟩ := (licensed_iff _).mp j
  exact h a b ((parse_iff ..).mp l).1 ((parse_iff ..).mp p).1
    (congrArg Reading.base (recover_merge l p g))

theorem minimum (b : String) (h : Valid b) : 1 ≤ b.data.length := by
  cases k : b.data with
  | nil => have a := h.2; simp [k] at a
  | cons => simp

theorem short (b : String) (h : b.data.length < 20) : Safe b := by
  rintro a c k j rfl
  have left := minimum _ k
  have right := minimum _ j
  have e : 12 ≤ (span a.cue a.labial a.glide).data.length := by
    rcases a with ⟨_,_,v,m,g⟩
    change 12 ≤ (span v m g).data.length
    cases v <;> cases m <;> cases g <;> decide
  have i : 6 ≤ c.item.expected.data.length := by cases c.item <;> decide
  simp only [fuse,String.data_append,List.length_append] at h
  omega

/-- Every subject ends in long ī. A dictionary without this vowel
inside its object bases admits no accidental mergers, at any length. -/
theorem no_long_i (b : String) (h : 'ī' ∉ b.data) : Safe b := by
  rintro a c _ _ rfl
  have k : 'ī' ∈ c.item.expected.data := by cases c.item <;> decide
  exact h (by simp [fuse,String.data_append,k])

def seed : Reading := ⟨.cow,"j",.place,true,true⟩

theorem sharp :
    (fuse seed seed).base.data.length = 20 ∧
    parse (render seed) = some seed ∧
    parse (render seed ++ render seed) = some (fuse seed seed) := by
  refine ⟨rfl,(parse_iff ..).mpr ⟨?_,rfl⟩,(parse_iff ..).mpr ⟨?_,(fused _ _).symm⟩⟩ <;>
    unfold Valid <;> decide +kernel

end Panini.Whole.StreamCut
