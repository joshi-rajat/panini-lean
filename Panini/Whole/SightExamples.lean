import Panini.Whole.SightTest

/-!
# Constructed reading tests

Keep the order of the nouns fixed throughout. Word boundaries are
separate. Two kings and two boys can exchange roles without a change
of form. With three of each, both nominal forms distinguish the roles.
-/

namespace Panini.Whole.Sight

def pair (m n : Nat) : Scene :=
  {event := 9, action := .see, time := (PresentGrade.sample .see).time,
   first := ⟨1,.alternating (.anStem .king),m⟩,
   second := ⟨2,.ordinary "bāla" .masc,n⟩}

def neuters (m n : Nat) : Scene :=
  {event := 9, action := .see, time := (PresentGrade.sample .see).time,
   first := ⟨1,.ordinary "mitra" .neuter,m⟩,
   second := ⟨2,.ordinary "apatya" .neuter,n⟩}

theorem examples :
    analyses (pair 2 2) ("rājānau","bālau","paśyataḥ") = [.first,.second] ∧
    analyses (pair 2 2) ("rājānau","bālau","paśyati") = [] ∧
    analyses (pair 1 1) ("rājā","bālam","paśyati") = [.first] ∧
    analyses (pair 1 1) ("rājānam","bālaḥ","paśyati") = [.second] ∧
    analyses (pair 3 3) ("rājānaḥ","bālān","paśyanti") = [.first] ∧
    analyses (neuters 3 5) ("mitrāṇi","apatyāni","paśyanti") = [.first,.second] ∧
    analyses (neuters 1 5) ("mitram","apatyāni","paśyati") = [.first] ∧
    analyses (neuters 1 5) ("mitram","apatyāni","paśyanti") = [.second] := by
  decide +kernel

end Panini.Whole.Sight
