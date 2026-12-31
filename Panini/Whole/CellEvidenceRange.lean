import Panini.Whole.CellEvidenceGate

/-!
# Restricting the candidate cells before reading the noun

The possible cases in each setting fit in one of four sets. The
inclusion is deliberately one way. A missing link may leave no cases.
-/

namespace Panini.Whole.CellEvidence
open Batch Certified CaseAssignment Cases
open B063 (Case Count)

inductive Range where
  | object | target | dependent | standard
  deriving DecidableEq

def choices : Range → List Case
  | .object => [.acc,.instr,.abl]
  | .target => [.acc,.dat]
  | .dependent => [.instr,.gen,.loc]
  | .standard => [.abl,.gen]

def group : Ground → Range
  | .between _ | .sign _ | .recognition _ | .cause _ | .extent _ => .object
  | .slight _ | .purpose _ => .target
  | .apposed _ | .time _ | .owner _ | .dedication _ | .praise _ | .eager _ => .dependent
  | .reference _ | .comparison _ => .standard

theorem together (x : Apposed) (n : Count) (c d : Case) :
    CaseOptions.Together (x.join (canonical () n c)) d ↔ c = d := by
  simp [CaseOptions.Together,Apposed.join,Reads,canonical,B063.readSupIff]
  exact ⟨fun h => h.1.1,by rintro rfl; exact ⟨⟨rfl,rfl⟩,rfl,rfl⟩⟩

theorem applies (g : Ground) (n : Count) (c : Case) (h : Permits g n c) :
    c ∈ choices (group g) := by
  cases g <;> simp only [group,choices,List.mem_cons,List.not_mem_nil,or_false]
  all_goals
    simp only [Permits,gate,Test.along,Test.either,localRule,Alternatives.indication,
      CaseAssignment.betweenSpec,CaseOptions.goalSpec,CaseOptions.slightSpec,
      CaseOptions.indicationSpec,CaseOptions.recognizeSpec,CaseOptions.causalSpec,
      CaseOptions.qualitySpec,overt,CaseOptions.explicitSpec,CaseOptions.pronominalSpec,
      CaseOptions.distanceSpec,CaseAssignment.distanceSpec,CaseAssignment.timeSignSpec,
      CaseAssignment.disregardSpec,Genitives.ownershipSpec,Genitives.engagedSpec,
      Genitives.externalSpec,Genitives.esteemSpec,Genitives.eagernessSpec,together,
      Reads,canonical] at h
    cases c <;> simp [CaseOptions.Together,Apposed.join,Reads] at h ⊢

end Panini.Whole.CellEvidence
