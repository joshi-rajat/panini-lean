import Panini.Whole.Alternatives

/-!
# Regression checks on complete derivations

The occurrence identifiers in each example are local to that example.
-/

namespace Panini.Whole.Examples
open Certified.CaseAssignment Cases Construction Alternatives

def travel : Clause :=
  {arg := ⟨⟨1,2,.object⟩,[]⟩, verb := ⟨1,.motion,.bodily,.finite⟩}

def purpose : Clause :=
  {travel with verb := ⟨1,.other,.bodily,.omitted⟩, purposes := [(3,1)]}

def destination (x : Clause) :=
  (Objects.plan.plan.derive false).outputs ⟨x,"grāma",.masc,1⟩

theorem object_controls :
    destination travel = ["grāmam","grāmāya"] ∧
    destination {travel with traversed := [4,2]} = ["grāmam"] ∧
    destination {travel with traversed := [4,3]} = ["grāmam","grāmāya"] ∧
    destination purpose = ["grāmāya"] ∧
    destination {purpose with purposes := [(1,1)]} = ["grāmam"] ∧
    destination {purpose with purposes := [(1,3)]} = ["grāmam"] ∧
    destination {purpose with verb := ⟨4,.other,.bodily,.omitted⟩} = [] ∧
    destination {purpose with arg := ⟨⟨1,2,.object⟩,[⟨⟨1,2,.object⟩,some .ting⟩]⟩} = [] := by
  decide +kernel

def apart (id k : Nat) : Input (Graph Term) :=
  ⟨⟨id,[(⟨"vinā",.particle,.separation⟩,2)]⟩,"rāma",.masc,k⟩

theorem separation_controls :
    (separated.plan.derive false).outputs (apart 2 1) = ["rāmam","rāmeṇa","rāmāt","rāmād"] ∧
    (separated.plan.derive true).outputs (apart 2 2) = ["rāmau","rāmābhyām","rāmābhyām"] ∧
    (separated.plan.derive false).outputs (apart 2 3) = ["rāmān","rāmaiḥ","rāmebhyaḥ"] ∧
    (separated.plan.derive true).outputs (apart 3 2) = [] := by decide +kernel

def temporal (edges : List (Nat × Nat)) : Input Indication :=
  ⟨⟨7,.action 1,.action 2,[1],[(1,7)],edges⟩,"deva",.masc,2⟩

theorem genitive_locative :
    (indication.plan.derive true).outputs (temporal [(7,2)]) = ["devayoḥ"] ∧
    (indication.plan.derive true).outputs (temporal [(2,7)]) = ["devayoḥ","devayoḥ"] ∧
    ((indication.plan.derive true).run (temporal [(2,7)])).map (fun p => p.1.1) =
      [(.gen,.du),(.loc,.du)] := by decide +kernel

end Panini.Whole.Examples
