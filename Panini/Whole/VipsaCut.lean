import Panini.Whole.VipsaLanguage

/-!
# The cut determined by a proposed predicate

The rightmost word ends in ḥ at pause. Subtract its length
and split the remaining display in half. Drop one final o
before restoring the thematic a. Candidate runs will check
the actual letters too, so subtraction on short or ill-formed
strings introduces no additional readings.
-/

namespace Panini.Whole.Vipsa
open Batch Nominal

def width (w t : String) := ((w.data.length - t.data.length - 1) / 2) - 1

def restore (w t : String) :=
  String.mk (w.data.take (width w t) ++ ['a'])

theorem size (b d : String) :
    (display b d).data.length = 2 * b.data.length + d.data.length + 4 := by
  simp only [display,String.data_append,List.length_append,
    show "o".data.length = 1 from rfl,show "aḥ".data.length = 2 from rfl]
  omega

theorem restores {s t b d} (a : BaseOf s b) (f : BaseOf t d) :
    restore (display b d) t = s := by
  have w : width (display b d) t = b.data.length := by
    simp only [width,size,f.1,List.length_append,List.length_singleton]
    omega
  rw [restore,w]
  simp [display,String.data_append,List.append_assoc,List.take_left,← a.1]

theorem fixed {x k w} (h : Expresses x k w) : restore w k.predicate = x.stem := by
  obtain ⟨_,b,d,f,g,rfl⟩ := h
  exact restores f g

theorem identified {x y k j w} (a : Expresses x k w) (f : Expresses y j w) :
    x.stem = y.stem ↔ k.predicate = j.predicate := by
  constructor
  · intro e
    obtain ⟨_,b,d,u,g,rfl⟩ := a
    obtain ⟨_,c,r,p,q,h⟩ := f
    have r1 := (parse_iff ..).mpr u
    rw [e,(parse_iff ..).mpr p] at r1
    obtain rfl := Option.some.inj r1
    have z := congrArg String.data h
    simp only [display,String.data_append,List.append_cancel_left_eq,
      List.append_cancel_right_eq] at z
    exact String.ext (by rw [g.1,q.1,z])
  · intro e
    rw [← fixed a,← fixed f,e]

end Panini.Whole.Vipsa
