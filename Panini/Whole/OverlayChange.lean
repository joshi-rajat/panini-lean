import Panini.Whole.SnapshotOrder

/-!
# Replaying edits on overlapping stretches

Each offset counts sounds in the word as it stands just before that
edit. Check the old stretch, even if the client cannot see this change.
An empty old stretch is an insertion, only through the end of the word.
There is no assumption of equal lengths, disjointness or unique matches.
-/

namespace Panini.Whole.Overlay
open Snapshot Visibility

structure Change where
  offset : Nat
  edit : Edit

def Replaces (a : Change) (x y : Span) :=
  ∃ p q : Span, a.offset = p.length ∧
    x = p ++ a.edit.old ++ q ∧ y = p ++ a.edit.new ++ q

def applyAt (a : Change) (x : Span) : Option Span :=
  let p := x.take a.offset
  let q := x.drop (a.offset + a.edit.old.length)
  if a.offset ≤ x.length ∧ x = p ++ a.edit.old ++ q then
    some (p ++ a.edit.new ++ q)
  else none

theorem splice (a : Change) (p q : Span) (h : a.offset = p.length) :
    applyAt a (p ++ a.edit.old ++ q) = some (p ++ a.edit.new ++ q) := by
  have k : p.length ≤ (p ++ a.edit.old ++ q).length := by simp
  have d : (p ++ a.edit.old ++ q).drop (p.length + a.edit.old.length) = q := by
    rw [← List.length_append,List.drop_left]
  have t : (p ++ a.edit.old ++ q).take p.length = p := by
    rw [List.append_assoc,List.take_left]
  simp only [applyAt,h,k,d,t,eq_self,true_and,if_true]

theorem exact (a : Change) (x y : Span) :
    applyAt a x = some y ↔ Replaces a x y := by
  constructor
  · simp only [applyAt,Option.ite_none_right_eq_some,Option.some.injEq]
    rintro ⟨⟨h,k⟩,d⟩
    exact ⟨_,_,by rw [List.length_take,Nat.min_eq_left h],k,d.symm⟩
  · rintro ⟨p,q,h,rfl,rfl⟩
    exact splice a p q h

theorem deterministic {a : Change} {x y z : Span} (h : Replaces a x y)
    (g : Replaces a x z) : y = z :=
  Option.some.inj (((exact ..).mpr h).symm.trans ((exact ..).mpr g))

/-- Disjoint replacements commute when each offset is measured in the
appropriate version. A deletion or insertion shifts the later position. -/
theorem commute (p m q : Span) (a b : Edit) :
    let x := p ++ a.old ++ m ++ b.old ++ q
    let y := p ++ a.new ++ m ++ b.new ++ q
    let first := (applyAt ⟨p.length,a⟩ x).bind (applyAt ⟨(p ++ a.new ++ m).length,b⟩)
    let second := (applyAt ⟨(p ++ a.old ++ m).length,b⟩ x).bind (applyAt ⟨p.length,a⟩)
    first = some y ∧ second = some y := by
  dsimp only
  have l (t : Span) : applyAt ⟨p.length,a⟩ (p ++ a.old ++ m ++ t ++ q) =
      some (p ++ a.new ++ m ++ t ++ q) := by
    simpa only [List.append_assoc] using splice ⟨p.length,a⟩ p (m ++ t ++ q) rfl
  have r (t : Span) : applyAt ⟨(p ++ t ++ m).length,b⟩ (p ++ t ++ m ++ b.old ++ q) =
      some (p ++ t ++ m ++ b.new ++ q) :=
    splice ⟨_,b⟩ (p ++ t ++ m) q rfl
  rw [l,r]
  exact ⟨r _,l _⟩

end Panini.Whole.Overlay
