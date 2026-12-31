import Panini.Whole.LooseSeed

/-!
# One concrete replay for any requested number of episodes

The range check itself never needs to allocate the expanded history.
Only a successful request to build the actual inputs uses that space.
-/

namespace Panini.Whole.Loose
open Bhuj
open Group (Part flatten)

def assignment (w : String) (n : Nat) :=
  if n = (roots w).length then seed w
  else enlarge (n - (roots w).length) (seed w)

theorem fits (w : String) (n : Nat) (h : Possible w n) :
    (∃ cs, Letters w (assignment w n) cs) ∧ (flatten (assignment w n)).length = n := by
  obtain ⟨f,k,a⟩ := (possibilities ..).mp h
  obtain ⟨g,⟨cs,r⟩,t⟩ := seed_ok w f
  have u := recover_roots r
  rw [(fixed _).mpr g] at u
  unfold assignment
  split
  · rename_i m
    exact ⟨⟨cs,r⟩,(congrArg List.length u).symm.trans m.symm⟩
  · rename_i m
    have d : ¬Once (seed w) := fun z => m (a (t z)).symm
    refine ⟨⟨_,(same (unchanged _ _) _ _).mpr r⟩,?_⟩
    rw [extended _ _ d,← u]
    exact Nat.add_sub_of_le k

def replay (w : String) (n : Nat) : Option Scene :=
  if (fast w).contains n then some (timed (assignment w n)) else none

def Witness (w : String) (n : Nat) (r : Scene) :=
  w ∈ grammar.outputs r ∧ (Group.heard r.blocks).length = n

theorem sound (w : String) (n : Nat) (r : Scene) (e : replay w n = some r) :
    Witness w n r := by
  rw [replay] at e
  split at e
  · rename_i h
    cases e
    obtain ⟨⟨cs,g⟩,q⟩ := fits w n (by rw [equals,answer_iff] at h; exact h)
    have z := (reader ..).mp ((timed_iff ..).mpr g)
    have j := realizing (assignment w n)
    refine ⟨(outputs ..).mpr ⟨_,(Bhuj.exact ..).mp z⟩,?_⟩
    rw [Group.forget j.2,j.1,q]
  · contradiction

theorem complete (w : String) (n : Nat) :
    (replay w n).isSome = true ↔ ∃ r, Witness w n r := by
  rw [← show (fast w).contains n = true ↔ ∃ r, Witness w n r from fast_iff ..,replay]
  cases (fast w).contains n <;> simp

end Panini.Whole.Loose
