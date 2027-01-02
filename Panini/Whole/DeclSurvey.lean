import Panini.Whole.DeclIntervention

/-! # Linked text queries for a hidden combination of rule order and lexical scope -/

namespace Panini.Whole.DeclSurvey
open DeclOrders (Rank five)
open DeclIntervention (Setting Question answer strict later both normalize)
open DeclRiverScope (Policy)
open DeclPriority (Profile)

inductive Probe where
  | il | id | iu | ld | lu | midL | midI | late | early
  deriving DecidableEq, Repr

def bank : List Probe := [.il,.id,.iu,.ld,.lu,.midL,.midI,.late,.early]

def plain (p : Profile) : Question :=
  ⟨DeclRiverScope.later,
   ⟨{(DeclJointOrders.test p).roster with
       names := fun i => if i == 1 then [.ordinary "avastāra" .masc] else []},
       if p.locus && p.instrument then "avastāretrapaśyati" else "avastāramatrapaśyati"⟩,[]⟩

def mixed (locus : Bool) : Question :=
  ⟨DeclRiverScope.later,
   ⟨{(DeclJointOrders.test five[0]).roster with
       names := fun i => [.ordinary (if i == 1 then "avatāra" else "avastāra") .masc]},
      if locus then "avastārovatāretrapaśyati" else "avastārovatāreṇātrapaśyati"⟩,[]⟩

def query : Probe → Question
  | .il => plain five[0]
  | .id => plain five[1]
  | .iu => plain five[2]
  | .ld => plain five[3]
  | .lu => plain five[4]
  | .midL => mixed true
  | .midI => mixed false
  | .late => ⟨DeclRiverScope.later,⟨DeclRiverScope.swapped,DeclRiverScope.other⟩,[]⟩
  | .early => ⟨DeclInfer.trial 4,⟨DeclStory.twins,DeclStory.line⟩,[]⟩

def replies (h : Setting) := bank.map fun t => answer h (query t)

def predict (h : Setting) (probe : Probe) :=
  let l := h.policy.last
  let b (p : Profile) := DeclQuestions.bit h.order p
  match probe with
  | .il => !b five[0]
  | .id => !b five[1]
  | .iu => !b five[2]
  | .ld => !b five[3]
  | .lu => !b five[4]
  | .midL => l && !b five[0]
  | .midI => l && b five[0]
  | .late => l
  | .early => h.policy.sight && l

def policies : List Policy := [strict,⟨true,false⟩,later,both]

theorem policies_all (g : Policy) : g ∈ policies := by
  obtain ⟨_|_,_|_⟩ := g <;> decide

theorem results : ∀ x ∈ DeclOrders.ranks, ∀ g ∈ policies,
    replies ⟨x,g⟩ = bank.map (predict ⟨x,g⟩) := by
  decide +kernel

theorem observed (h : Setting) (p : Probe) : answer h (query p) = predict h p := by
  obtain ⟨x,g⟩ := h
  exact List.map_inj_left.mp (results x (DeclOrders.all_ranks x) g (policies_all g))
    p (by cases p <;> decide)

end Panini.Whole.DeclSurvey
