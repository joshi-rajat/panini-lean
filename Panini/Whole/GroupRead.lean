import Panini.Whole.GroupExtremes

/-!
# Reading the actions from a continuous string with no grouping supplied

Restrict to readings in which the t count reaches its episode bound.
This still quantifies over all accepted input scenes and all suffixes.
The parser does not take the list of episodes or its length as input.
-/

namespace Panini.Whole.Group
open Bhuj

def parse : List Char → Option (List Act)
  | ['v','r','a','j','a','t','i'] => some []
  | 'b' :: 'h' :: 'u' :: 'k' :: 't' :: 'v' :: 'ā' :: l => (parse l).map (.eat :: ·)
  | 'p' :: 'ī' :: 't' :: 'v' :: 'ā' :: l => (parse l).map (.drink :: ·)
  | _ => none

theorem from_text (as : List Act) : parse (heardText as).data = some as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    cases a
    · change (parse (heardText as).data).map (Act.eat :: ·) = _
      rw [ih]
      rfl
    · change (parse (heardText as).data).map (Act.drink :: ·) = _
      rw [ih]
      rfl

theorem to_text (l : List Char) (as : List Act) (h : parse l = some as) :
    l = (heardText as).data := by
  induction l using parse.induct generalizing as with
  | case1 => rw [parse] at h; cases h; rfl
  | case2 l ih | case3 l ih =>
    rw [parse] at h
    obtain ⟨ys,k,rfl⟩ := Option.map_eq_some.mp h
    rw [ih _ k]
    rfl
  | case4 => rw [parse] at h <;> first | assumption | contradiction

theorem parse_iff (w : String) (as : List Act) :
    parse w.data = some as ↔ w = heardText as :=
  ⟨fun k => String.ext (to_text _ _ k),by rintro rfl; exact from_text _⟩

def Full (w : String) (ps : List Part) :=
  ∃ as, Fits as ps w ∧ tally w = as.length + 1

theorem full_iff (w : String) (ps : List Part) :
    Full w ps ↔ ∃ as, parse w.data = some as ∧ ps ∈ split as := by
  constructor
  · rintro ⟨as,⟨x,bs,cs,rfl,rfl,m⟩,k⟩
    obtain ⟨v,rfl⟩ := (normal ..).mp m
    obtain ⟨q,rfl⟩ := (bound v).2.mp k
    exact ⟨_,(parse_iff ..).mpr (says bs q),(lists ..).mpr ⟨rfl,q⟩⟩
  · rintro ⟨as,p,m⟩
    rw [(parse_iff ..).mp p]
    exact ⟨_,(exact ..).mp m,visible _⟩

def recover (w : String) := (parse w.data).toList.flatMap split

theorem sound_complete (w : String) (ps : List Part) :
    ps ∈ recover w ↔ Full w ps := by
  simp [full_iff,recover,List.mem_flatMap]

end Panini.Whole.Group
