import Panini.Whole.LoosePairs

/-!
# Can the spelling alone rule out longer histories?

If any analysis uses a pair then it can be enlarged. If a valid
analysis uses only singles, it prints ordinary ktvā throughout.
In the latter case all groupings of coincident neighboring actions
from Group.split can be replayed on that same continuous spelling.
-/

namespace Panini.Whole.Loose
open Bhuj
open Group (Part part flatten)

theorem ordinary {x : Main} {bs : List Block} {cs : List Choice}
    (v : Authorized x bs cs) (m : Once (bs.map part)) :
    cs = List.replicate bs.length .gerund := by
  induction bs generalizing cs with
  | nil => cases cs <;> first | rfl | contradiction
  | cons b bs ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      rw [Authorized] at v
      rw [List.map_cons,single] at m
      have k : b.tail = [] := List.length_eq_zero_iff.mp m.1
      have g := v.2.1
      simp [frequent,k,menus] at g
      rw [List.length_cons,List.replicate_succ,ih v.2.2 m.2,g]

theorem transparent {w : String} {ps : List Part} {cs : List Choice}
    (h : Letters w ps cs) (m : Once ps) :
    w = Group.heardText (roots w) := by
  have z := recover_roots h
  rw [short _ m] at z
  rw [z]
  obtain ⟨r,rfl,g⟩ := h
  obtain ⟨a,rfl⟩ := (normal ..).mp ((Bhuj.exact ..).mp g)
  rw [ordinary a m,Group.says _ ((fixed _).mp (short _ m))]

theorem restore {w : String} {ps : List Part}
    (h : w = Group.heardText (roots w)) (g : ps ∈ Group.split (roots w)) :
    ∃ cs, Letters w ps cs := by
  have k : Group.Full w ps := (Group.full_iff ..).mpr ⟨_,(Group.parse_iff ..).mpr h,g⟩
  obtain ⟨v,_,cs,e⟩ := (Group.witnesses ..).mp k
  exact ⟨cs,_,v,(reader ..).mp e⟩

theorem flexibility (w : String) :
    Flexible w ↔ Productive w ∧ ¬Group.Alternating (roots w) := by
  constructor
  · rintro ⟨ps,cs,h,m⟩
    have g : core ps ∈ Group.split (roots w) :=
      (Group.lists ..).mpr ⟨(recover_roots h).symm,bounded _⟩
    exact ⟨⟨_,_,h⟩,fun v => m ((single_core _).mp ((pairing _).mp v _ g))⟩
  · rintro ⟨⟨ps,cs,h⟩,q⟩
    by_cases g : Once ps
    · apply Classical.byContradiction
      intro none
      apply q
      apply (pairing _).mpr
      intro l k
      obtain ⟨ds,f⟩ := restore (transparent h g) k
      exact Classical.byContradiction (fun n => none ⟨l,ds,f,n⟩)
    · exact ⟨ps,cs,h,g⟩

theorem possibilities (w : String) (n : Nat) :
    Possible w n ↔ Productive w ∧ (roots w).length ≤ n ∧
      (Group.Alternating (roots w) → (roots w).length = n) := by
  rw [counts,flexibility]
  by_cases h : Group.Alternating (roots w) <;> simp [h]
  exact fun p _ => .inr p

end Panini.Whole.Loose
