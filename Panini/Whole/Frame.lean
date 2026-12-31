import Panini.Whole.PrePause
import Panini.Clause

/-!
# A common finite reading controls two pre-pause noun derivations

Use exactly Clause's fixed event, participants and order. The expression
record comes from the finite analysis, never from an observed ending.
The outputs are pre-pause tails including the unchanged lexical prefix.
Neither bāl nor phal requires an internal nasal change in this frame.
-/

namespace Panini.Whole.Frame
open Grammar Batch Integration Nominal Construction
open Clause (Reading actorCase size)
open B063 (Case Count)

def marks (r : Reading) :=
  (Roles.finiteMark? (Personal.useOf (Clause.request r)) 0 1 r.voice).toList

def boys (r : Reading) : Input Certified.CaseAssignment.Argument :=
  ⟨Arguments.argument (marks r) ⟨0,1,.kartr⟩,"bāla",.masc,size r.cooks⟩

def fruit (r : Reading) : Input Certified.CaseAssignment.Argument :=
  ⟨Arguments.argument (marks r) ⟨0,2,.karman⟩,"phala",.neuter,size r.fruit⟩

def nouns := Arguments.simple.plan.before

theorem rows (r : Reading) (n : Count) :
    Arguments.simple.plan.rows (boys r).context (Roles.nominalCount n) = [actorCase r.voice] ∧
    Arguments.simple.plan.rows (fruit r).context (Roles.nominalCount n) =
      [NumberCase.directCase r.voice.objectCase] := by
  rcases r with ⟨v,a,p⟩
  cases v <;> cases n <;> constructor <;> rfl

theorem numbered (n : Count) : Numbered (size n) n := by
  cases n <;> simp [size,Numbered]

-- connects: Panini.Whole.PrePause | Panini.Clause | actors | The new branch uses the affix being edited before pause. It agrees with the earlier reconstruction by case and number at all six actor cells.
theorem actors (s : Bool) (r : Reading) :
    ((nouns s).outputs (boys r)).map (fun t => t.base ++ t.text) =
      Clause.beforePause (actorCase r.voice,r.cooks) := by
  rw [nouns,before_outputs _ _ _ "bāl" r.cooks ((parse_iff _ _).mp rfl) (numbered _)]
  rw [(rows _ _).1]
  simp [Clause.beforePause,table_agrees,boys]

theorem patients (s : Bool) (r : Reading) :
    ((nouns s).outputs (fruit r)).map (fun t => t.base ++ t.text) =
      [Clause.patientWord r.fruit] := by
  rw [nouns,before_outputs _ _ _ "phal" r.fruit ((parse_iff _ _).mp rfl) (numbered _)]
  rw [(rows _ _).2]
  rcases r with ⟨v,a,p⟩
  cases v <;> cases p <;> rfl

abbrev Limb := Before × Tail

def spells (p : Limb) := p.2.base ++ p.2.text

def Proper (i : Input Certified.CaseAssignment.Argument) (p : Limb) :=
  let t := p.1
  Arguments.simple.plan.Selects i t.1 t.2.1 ∧
    Attached t.2.1 t.2.2.1 t.2.2.2.1 ∧ Resolved t.2.2.2.1 t.2.2.2.2 p.2

theorem proper_iff (s : Bool) (i : Input Certified.CaseAssignment.Argument) (p : Limb) :
    p ∈ (nouns s).run i ↔ Proper i p :=
  Arguments.simple.plan.before_iff s i p.1 p.2

theorem proper_cell (i : Input Certified.CaseAssignment.Argument) (p : Limb)
    (h : Proper i p) : p.1.1.1 ∈ Arguments.simple.plan.rows i.context
      (Roles.nominalCount p.1.1.2) ∧ Numbered i.count p.1.1.2 :=
  ⟨(Arguments.simple.plan.exactRows _ _ _).mpr h.1.2.2.1,h.1.2.1⟩

theorem fixed_cells (r : Reading) (a p : Limb) (ha : Proper (boys r) a)
    (hp : Proper (fruit r) p) :
    a.1.1 = (actorCase r.voice,r.cooks) ∧
    p.1.1 = (NumberCase.directCase r.voice.objectCase,r.fruit) := by
  obtain ⟨ca,na⟩ := proper_cell _ _ ha
  obtain ⟨cp,np⟩ := proper_cell _ _ hp
  rw [(rows _ _).1,List.mem_singleton] at ca
  rw [(rows _ _).2,List.mem_singleton] at cp
  exact ⟨Prod.ext ca (number_unique na (numbered _)),Prod.ext cp (number_unique np (numbered _))⟩

end Panini.Whole.Frame
