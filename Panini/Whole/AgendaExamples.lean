import Panini.Whole.AgendaSentence

/-!
# Strategies that exercise both ways of observing a neighbor

Use the last open cell, or switch direction in response to a recorded
gerund. No complete spelling is supplied to either strategy.
-/

namespace Panini.Whole.Agenda

def last : State → Nat
  | [] => 0
  | _ :: s => if 0 < rank s then last s + 1 else 0

def right : Strategy where
  pick := last
  openCell s := by
    induction s with
    | nil => simp [rank]
    | cons a s ih =>
      rcases a with ⟨b,r⟩
      intro p
      rw [last]
      split
      · rename_i h
        exact ih h
      · rename_i h
        cases r with
        | none => rfl
        | some =>
          simp [rank] at p
          exact (h p).elim

def hasGerund (s : State) :=
  s.any fun a => a.2.any fun r => r.1 == .gerund

def adaptive : Strategy where
  pick s := if hasGerund s then right.pick s else left.pick s
  openCell s h := by
    split
    · exact right.openCell s h
    · exact left.openCell s h

def bySuffix : Policy := fun a => if a.1 == .ktva then right else adaptive

def three : Trip.Request :=
  ⟨Trip.subject .cow true 6,[Bhuj.prior .eat 1 true,Bhuj.prior .drink 3 true,
    Bhuj.prior .eat 5 true]⟩

theorem switches :
    adaptive.pick (initial three.blocks) = 0 ∧
      ∃ s ∈ step three.lead.last adaptive (initial three.blocks), adaptive.pick s = 2 := by
  refine ⟨rfl,?_⟩
  let b := Bhuj.prior .eat 1 true
  let t := initial [Bhuj.prior .drink 3 true,Bhuj.prior .eat 5 true]
  let z := Bhuj.sounded b .water .gerund
  refine ⟨(b,some (.gerund,z)) :: t,?_,rfl⟩
  change _ ∈ edits _ ((b,none) :: t) 0
  refine (now ..).mpr ⟨.water,.gerund,z,rfl,(Bhuj.trial ..).mpr ⟨?_,by decide,rfl⟩,rfl⟩
  exact ((Bhuj.selection _ _ .ktva).mp (by decide +kernel)).1

end Panini.Whole.Agenda
