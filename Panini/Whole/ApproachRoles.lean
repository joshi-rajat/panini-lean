import Panini.Whole.ApproachProduct
import Panini.Whole.VipsaClause
import Panini.Whole.UniqueRow

/-!
# Give an agent and an object their actual slots

The event and its two role assignments are input. The personal
ending expresses the agent. Arbitrary earlier marks can also
express the object. When they do, it has the first case on
intrinsic content alone, even though the neuter spelling stays am.
-/

namespace Panini.Whole.Approach
open Batch Certified Integration Nominal Construction
open CaseAssignment (Argument Expression Unexpressed)
open B063 (Case Count)

theorem script (q : B126.Phone) :
    (Ru.spell [q]).data ≠ [] ∧
    (Ru.spell [q]).data.all Retroflex.iast = true := by
  cases q with
  | p x => cases x <;> decide
  | _ => decide

theorem spell_cons (q : B126.Phone) (xs : B126.Form) :
    Ru.spell (q :: xs) = Ru.spell [q] ++ Ru.spell xs := by
  unfold Ru.spell
  rw [← Grammar.Phonemes.spell_append]
  rfl

theorem alphabet (xs : B126.Form) : (Ru.spell xs).data.all Retroflex.iast = true := by
  induction xs with
  | nil => rfl
  | cons q xs ih => rw [spell_cons,String.data_append,List.all_append,(script q).2,ih]; rfl

theorem base (s : Stem) : BaseOf s.word s.body := by
  refine ⟨by simp [Stem.word],?_,?_⟩
  · rw [Stem.body,Stem.sounds,spell_cons,String.data_append]
    simp [(script s.first).1]
  · simpa [Retroflex.iast,Stem.body] using (List.all_eq_true.mp (alphabet s.sounds))

structure Roles where
  event : Nat
  actor : Nat
  goal : Nat
  prior : List Expression := []

def Roles.agent (r : Roles) : CaseAssignment.Slot := ⟨r.event,r.actor,.agent⟩
def Roles.patient (r : Roles) : CaseAssignment.Slot := ⟨r.event,r.goal,.object⟩
def Roles.marks (r : Roles) : List Expression := ⟨r.agent,some .ting⟩ :: r.prior
def Roles.left (r : Roles) : Argument := ⟨r.agent,r.marks⟩
def Roles.right (r : Roles) : Argument := ⟨r.patient,r.marks⟩

def Free (r : Roles) := Unexpressed ⟨r.patient,r.prior⟩

theorem test (r : Roles) : ¬Unexpressed r.left ∧ (Unexpressed r.right ↔ Free r) := by
  simp [Unexpressed,Roles.left,Roles.right,Roles.marks,Roles.patient,Roles.agent,Free]

def actor (r : Roles) (s : Stem) : Input Argument := ⟨r.left,s.word,.masc,1⟩
def goal (r : Roles) (s : Stem) : Input Argument := ⟨r.right,s.word,.neuter,1⟩
def plan := Arguments.simple.plan

theorem agent_row (r : Roles) (n : Count) (c : Case) :
    plan.permits r.left n c ↔ c = .nom := by
  change Arguments.Prescribed (Cases.canonical r.left n c) ↔ _
  simp only [Arguments.Prescribed,Cases.reads_iff]
  simp [Cases.canonical,(test r).1]

theorem object_row (r : Roles) (n : Count) (c : Case) :
    plan.permits r.right n c ↔ (Free r ∧ c = .acc) ∨ (¬Free r ∧ c = .nom) := by
  change Arguments.Prescribed (Cases.canonical r.right n c) ↔ _
  simp only [Arguments.Prescribed,Cases.reads_iff]
  change (Unexpressed r.right ∧ c = .acc ∨ ¬Unexpressed r.right ∧ c = .nom) ↔ _
  rw [(test r).2]

end Panini.Whole.Approach
