import Panini.Whole.CauseInterval

namespace Panini.Whole.Between
open Batch
open Certified.CaseAssignment

def trial (token : Nat) : Causes :=
  let i := Causee.trial .kr []
  let j := {i with facts := {i.facts with token}}
  {left := i, right := j, axis := .time, noun := .ordinary "māsa" .masc, count := 2}

theorem allowed : Unmarked (trial 5) := by
  have e : Nouns.Entry.Available (.ordinary "rāma" .masc) :=
    ⟨"rām",(Nominal.parse_iff ..).mp rfl⟩
  have p : Nouns.Entry.Available (.ordinary "māsa" .masc) :=
    ⟨"mās",(Nominal.parse_iff ..).mp rfl⟩
  refine ⟨⟨⟨e,by decide⟩,⟨e,by decide⟩,p,by decide⟩,by decide,.inl rfl,?_,?_,rfl,rfl⟩
  all_goals exact (Causee.multiple _).mp ⟨(Causee.choice ..).mp rfl,(Causee.choice ..).mp rfl⟩

theorem repeated : (choices false).run (trial 4) = [] :=
  no_duplicate _ _ _ _ rfl rfl rfl

theorem separated :
    ((choices false).outputs (trial 5)).length = 8 ∧
    ((choices false).outputs (trial 5)).Nodup ∧
    ((choices false).outputs {trial 5 with count := 1}).length = 12 := by
  decide +kernel

def extentRecord (stop : Nat) (extra : List (Subject × Measure.Segment)) : Measure.Record :=
  ⟨.time,⟨0,stop⟩,.action 4,
    [(.action 4,⟨40,stop⟩),(.action 4,⟨0,20⟩),(.action 5,⟨20,40⟩)] ++ extra,[4],[4]⟩

def covered := extentRecord 1000000000000 [(.action 4,⟨18,40⟩)]

def measured (x : Measure.Record) :=
  (Nouns.grammar Measure.fast.plan false).outputs ⟨x,.ordinary "māsa" .masc,2⟩

theorem shorten (x : Measure.Record) :
    measured x =
      (Nouns.grammar Extent.test.plan false).outputs ⟨Measure.compress x,.ordinary "māsa" .masc,2⟩ :=
  rfl

theorem testMeasure :
    Measure.first (extentRecord 1000000000000 []) = 20 ∧
    measured (extentRecord 1000000000000 []) = [] ∧
    measured covered = ["māsābhyām"] ∧
    measured {covered with achieved := [5]} = ["māsau"] ∧
    measured {covered with ended := [5]} = ["māsau"] ∧
    measured {covered with range := ⟨7,7⟩} = [] := by
  have h : Measure.first (extentRecord 1000000000000 []) = 20 := by
    apply Measure.unique
    change Measure.First [⟨40,1000000000000⟩,⟨0,20⟩] 0 20
    simp [Measure.First,Measure.Covered,Measure.Inside]
    omega
  have g : Measure.first covered = 1000000000000 := by
    apply Measure.unique
    change Measure.First [⟨40,1000000000000⟩,⟨0,20⟩,⟨18,40⟩] 0 1000000000000
    simp [Measure.First,Measure.Covered,Measure.Inside]
    omega
  have i : Measure.first {covered with achieved := [5]} = 1000000000000 := g
  have j : Measure.first {covered with ended := [5]} = 1000000000000 := g
  simp only [shorten,Measure.compress,h,g,i,j,true_and]
  repeat' first | exact rfl | constructor

end Panini.Whole.Between
