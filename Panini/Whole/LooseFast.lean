import Panini.Whole.LooseHint

/-!
# Verify the one proposed grouping, then inspect adjacent roots

The fast answer and the description by all compact readings agree
even on malformed strings.
-/

namespace Panini.Whole.Loose
open Bhuj
open Group (Part part)

def quick (w : String) := read (timed (candidate w)) w

theorem quick_iff (w : String) : (quick w).isSome = true ↔ Productive w := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨cs,m⟩
    exact ⟨_,_,(timed_iff ..).mp m⟩
  · rintro ⟨ps,cs,h⟩
    obtain ⟨v,rfl⟩ := (recognized ..).mp h
    obtain ⟨_,ds,k,r⟩ := rebuild ps cs v
    exact ⟨_,(timed_iff ..).mpr ((recognized ..).mpr ⟨k,r⟩)⟩

def fast (w : String) : Range :=
  if (quick w).isSome then
    let l := roots w
    if alternating l then .single l.length else .fromN l.length
  else .empty

theorem equals (w : String) : fast w = answer w := by
  rw [fast,answer]
  have f := (quick_iff w).trans (productive w)
  rw [← List.isEmpty_eq_false_iff] at f
  cases h : (plans w).isEmpty <;> cases k : (quick w).isSome <;> simp_all

theorem fast_iff (w : String) (n : Nat) :
    (fast w).contains n = true ↔
      ∃ r : Scene, w ∈ grammar.outputs r ∧ (Group.heard r.blocks).length = n := by
  rw [equals,counts_episodes]

theorem valid (w : String) : (quick w).isSome = true ↔ ∃ r : Scene, w ∈ grammar.outputs r := by
  rw [quick_iff]
  constructor
  · rintro ⟨_,cs,r,_,h⟩
    exact ⟨_,(outputs ..).mpr ⟨_,(Bhuj.exact ..).mp h⟩⟩
  · rintro ⟨r,h⟩
    obtain ⟨cs,m⟩ := (outputs ..).mp h
    exact ⟨_,cs,r,rfl,(Bhuj.exact ..).mpr m⟩

end Panini.Whole.Loose
