import Panini.Whole.PresentGrade
import Panini.Whole.Context
import Panini.Whole.Arguments

/-!
# Which of the two participants is the agent?

A supplied transitive event, two overt third-person nominals, no
additional role, agentive active present. Keep the lexical entries
and the number of referents fixed, but allow either role assignment.
The three pieces are citation forms at separate boundaries. External
sandhi, lexical plausibility, discourse constraints, other readings and
accent are outside this test of role recovery.
-/

namespace Panini.Whole.Sight
open Batch Grammar Certified
open CaseAssignment (Argument Unexpressed)
open B063 (Case Count)

structure Participant where
  id : Nat
  noun : Nouns.Entry
  count : Nat

inductive Event where
  | see | drink | cross
  deriving DecidableEq, Repr

def Event.root : Event → PresentGrade.Reading
  | .see => .see
  | .drink => .drink
  | .cross => .cross

structure Scene where
  event : Nat
  action : Event
  time : Tense.Calendar
  first : Participant
  second : Participant

inductive Side where
  | first | second
  deriving DecidableEq, Repr

def who (x : Scene) : Side → Participant
  | .first => x.first
  | .second => x.second

/-- The verb and the case tests receive the very same participant. -/
def predicate (x : Scene) (a : Side) : PresentGrade.Request :=
  {reading := x.action.root, time := x.time,
   party := ⟨(who x a).id,(who x a).count⟩}

def dependent (x : Scene) (a j : Side) : Nouns.Context Argument :=
  {noun := (who x j).noun, count := (who x j).count
   facts := ⟨⟨x.event,(who x j).id,if j = a then .agent else .object⟩,
      [⟨⟨x.event,(predicate x a).party.id,.agent⟩,some .ting⟩]⟩}

def role (a j : Side) : Case := if j = a then .nom else .acc

theorem assignment (x : Scene) (a j : Side) (n : Count) (c : Case) :
    Arguments.simple.plan.permits (dependent x a j).facts n c ↔ c = role a j := by
  change Arguments.Prescribed (Cases.canonical _ _ _) ↔ _
  simp only [Arguments.Prescribed,Cases.reads_iff]
  by_cases hj : j = a
  · subst j
    simp [Cases.canonical,Unexpressed,dependent,predicate,role]
  · simp [Cases.canonical,Unexpressed,dependent,predicate,role,hj,Arguments.row]

def noun (x : Scene) (a j : Side) :=
  (Nouns.grammar Arguments.simple.plan false).outputs (dependent x a j)

def Names (p : Participant) (c : Case) (w : String) :=
  ∃ n, Nominal.Numbered p.count n ∧ (c,n) ∈ Nouns.analyze p.noun w

-- connects: Panini.Whole.Arguments | Panini.Whole.Context | names | The verb expresses the agent while the competing nominal is still an unexpressed object.
theorem names (x : Scene) (a j : Side) (w : String) :
    w ∈ noun x a j ↔ Names (who x j) (role a j) w := by
  unfold noun Pass.outputs
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨⟨⟨c,n⟩,y,h⟩,_⟩,m,rfl⟩
    obtain ⟨k,z⟩ := (Nouns.inverse ..).mp ⟨y,h,m⟩
    rw [Nouns.read_iff,assignment] at z
    exact ⟨n,k,z.2 ▸ z.1⟩
  · rintro ⟨n,k,g⟩
    obtain ⟨y,h,m⟩ := (Nouns.inverse Arguments.simple.plan false (dependent x a j)
      w (role a j) n).mpr ⟨k,(Nouns.read_iff ..).mpr ⟨g,(assignment ..).mpr rfl⟩⟩
    exact ⟨_,m,rfl⟩

theorem usable (p : Participant) (c : Case) :
    (∃ w, Names p c w) ↔ p.noun.Available ∧ 0 < p.count := by
  let q : Nouns.Request := ⟨p.noun,c,p.count⟩
  have u (w : String) : Names p c w ↔ w ∈ (Nouns.inflect false).outputs q :=
    (Nouns.reverse false q w).symm
  simp only [u,Pass.realizes]
  exact exists_comm.trans ((Nouns.inflect false).progress q).symm

end Panini.Whole.Sight
