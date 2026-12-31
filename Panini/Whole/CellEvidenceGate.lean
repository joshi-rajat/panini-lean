import Panini.Whole.Alternatives
import Panini.Whole.Context
import Panini.Certified.Genitives

/-!
# From contextual evidence to case choices

We are given one ground for a proposed case, with no other grounds or
overrides. Each record means exactly the reading in the cited local
proof. The resulting cases are passed to a separate morphology check.
This asks which cells of the given paradigm are compatible. The caller
is responsible for the lexical link between a paradigm and its context.
In particular we make no ordinary short-a prediction for a pronoun.
-/

namespace Panini.Whole.CellEvidence
open Batch Certified CaseAssignment Cases
open B063 (Count Case)

structure Apposed where
  cause : CaseOptions.Factor
  associates : List Nat
  pronouns : List Nat
  partner : String
  number : Count

def Apposed.join (x : Apposed) (q : Query Unit) : CaseOptions.Apposition :=
  ⟨⟨x.cause,q.number,q.row,q.affix⟩,canonical x.partner x.number q.row,
    x.associates,x.pronouns⟩

def overt (x : Apposed) : Test Unit where
  accept q := CaseOptions.explicitCause (x.join q) || CaseOptions.pronominal (x.join q)
  allows q := CaseOptions.explicitSpec (x.join q) ∨ CaseOptions.pronominalSpec (x.join q)
  agrees q := by rw [Bool.or_eq_true,CaseOptions.exactOvert.iff_spec,
    CaseOptions.exactPronominal.iff_spec]

inductive Ground where
  | between (g : Graph Term)
  | purpose (g : CaseOptions.Goal)
  | slight (g : CaseOptions.Evaluation)
  | sign (g : Graph CaseOptions.Evidence)
  | recognition (g : CaseOptions.Predicate)
  | cause (g : CaseOptions.Factor)
  | apposed (g : Apposed)
  | reference (g : Graph CaseOptions.Word)
  | extent (g : CaseAssignment.Nominal)
  | time (g : Indication)
  | owner (g : Graph String)
  | dedication (g : Graph Genitives.Link)
  | comparison (g : Genitives.Comparison)
  | praise (g : Graph Genitives.Link)
  | eager (g : Graph Genitives.Link)

/-- The time and cause cases can have two applicable reasons. The
row enumeration retains a case just once if both reasons license it. -/
def gate : Ground → Test Unit
  | .between g => (localRule exactBetween).along (fun _ => g)
  | .purpose g => (localRule CaseOptions.exactGoal).along (fun _ => g)
  | .slight g => (localRule CaseOptions.exactSlight).along (fun _ => g)
  | .sign g => (localRule CaseOptions.exactIndication).along (fun _ => g)
  | .recognition g => (localRule CaseOptions.exactRecognize).along (fun _ => g)
  | .cause g => ((localRule CaseOptions.exactCausal).either
      (localRule CaseOptions.exactQuality)).along (fun _ => g)
  | .apposed g => overt g
  | .reference g => (localRule CaseOptions.exactDistance).along (fun _ => g)
  | .extent g => (localRule CaseAssignment.exactDistance).along (fun _ => g)
  | .time g => Alternatives.indication.along (fun _ => g)
  | .owner g => (localRule Genitives.exactOwnership).along (fun _ => g)
  | .dedication g => (localRule Genitives.exactEngaged).along (fun _ => g)
  | .comparison g => (localRule Genitives.exactExternal).along (fun _ => g)
  | .praise g => (localRule Genitives.exactEsteem).along (fun _ => g)
  | .eager g => (localRule Genitives.exactEagerness).along (fun _ => g)

def Permits (g : Ground) (n : Count) (c : Case) := (gate g).allows (canonical () n c)

def rows (g : Ground) (n : Count) := (gate g).plan.rows () (Grammar.Roles.nominalCount n)

theorem row (g : Ground) (n : Count) (c : Case) : c ∈ rows g n ↔ Permits g n c :=
  (gate g).plan.exactRows () n c

def plan : Construction Ground where
  rows g k := (gate g).plan.rows () k
  permits := Permits
  exactRows := row

-- connects: Panini.Whole.Cases | Panini.Whole.Context | recovered | Derive a full nominal history exactly for the cells supported both by a case prescription and the observed word.
theorem recovered (i : Nouns.Context Ground) (w : String) (c : Case) (n : Count) :
    (∃ x h, (((c,n),x,h),w) ∈ (Nouns.grammar plan false).run i) ↔
      Nominal.Numbered i.count n ∧ (c,n) ∈ Nouns.analyze i.noun w ∧ Permits i.facts n c := by
  rw [Nouns.inverse,Nouns.read_iff]
  rfl

end Panini.Whole.CellEvidence
