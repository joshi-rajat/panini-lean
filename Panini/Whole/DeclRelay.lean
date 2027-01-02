import Panini.Whole.DeclChainIndex

/-!
# An unbounded family of ambiguous continuations

Two singular individuals share one name. Both can see a third
participant with a different name. That third participant in turn can
see either of them. The unspaced clauses alternate. No two adjacent
lines are allowed to disagree about the individual mentioned at the
link. The ambiguity is in the referents alone.
-/

namespace Panini.Whole.DeclRelay
open DeclChain (Scene Port exitPort join paths)
open DeclStory (Reading)

def q := DeclInfer.trial 4

def forward : Scene := ⟨DeclStory.twins,DeclStory.line⟩

def backward : Scene :=
  ⟨{DeclStory.twins with
    facts := {event := 11,participants := [7,8,9],controls := [(9,7),(9,8)],
              goals := fun _ i => if i == 7 || i == 8 then 1 else 0}},
    "avastārovatāramatrapaśyati"⟩

def again : Nat → List Scene
  | 0 => []
  | n+1 => backward :: forward :: again n

def key (i : Nat) : Port :=
  some (⟨i,1⟩,.ordinary (if i == 9 then "avastāra" else "avatāra") .masc)

def exits (s : Scene) (u : Port) :=
  ((DeclChain.options q true s).filter (join u)).map fun z => exitPort z.2

theorem transitions :
    exits backward (key 9) = [key 7,key 8] ∧
    exits forward (key 7) = [key 9] ∧ exits forward (key 8) = [key 9] ∧
    exits backward (key 7) = [] := by decide +kernel

theorem initial :
    ((DeclInfer.read q true forward.roster forward.text).map fun t => exitPort t.2.2.2) =
      [key 9,key 9] := by decide +kernel

def count (ss : List Scene) (u : Port) := (paths q true ss u).length

theorem sum (s : Scene) (ss : List Scene) (u : Port) :
    count (s :: ss) u = ((exits s u).map (count ss)).sum := by
  simp only [count,paths,List.length_flatMap,List.length_map,exits,List.map_map,
    Function.comp_def]

theorem double (n : Nat) : count (again n) (key 9) = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,b,c,_⟩ := transitions
    rw [again,sum,a]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    rw [sum,sum,b,c]
    simp [ih,Nat.pow_succ,Nat.mul_two]

theorem total (n : Nat) : (DeclChain.read q true forward (again n)).length = 2 ^ (n+1) := by
  have e := congrArg (fun xs => (xs.map (count (again n))).sum) initial
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,double] at e
  rw [Nat.pow_succ,Nat.mul_two,← e]
  simp only [DeclChain.read,List.length_flatMap,List.length_map,List.map_map,Function.comp_def,count]

theorem indexed (n : Nat) :
    (DeclChainIndex.build q true forward (again n)).1 = 2 ^ (n+1) :=
  (DeclChainIndex.correct ..).1.trans (total n)

theorem range (n k : Nat) :
    (DeclChainIndex.build q true forward (again n)).2 k = none ↔ 2 ^ (n+1) ≤ k := by
  rw [DeclChainIndex.outside,indexed]

end Panini.Whole.DeclRelay
