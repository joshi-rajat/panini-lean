import Panini.Whole.CommandPair

/-!
# The intended relation and the underlying role

Keep the rule that supplied a specific genitive in the trace. A
lexical trigger and a semantic trigger can both succeed on the
same description. Enumerate the resulting case just once.
-/

namespace Panini.Whole.Related
open Batch Cases Certified.Genitives Certified.CaseAssignment
open B063 (Case Count)

inductive Ground where
  | knowledge | memory | improvement | ailment | wish | harm | deal | repetitions
  deriving DecidableEq, Repr

def grounds := [Ground.knowledge,.memory,.improvement,.ailment,.wish,.harm,.deal,.repetitions]

def rule : Ground → Test Frequency
  | .knowledge => (localRule exactKnowledge).along Frequency.event
  | .memory => (localRule exactMemory).along Frequency.event
  | .improvement => (localRule exactImprovement).along Frequency.event
  | .ailment => (localRule exactAilment).along Frequency.event
  | .wish => (localRule exactWish).along Frequency.event
  | .harm => (localRule exactInjury).along Frequency.event
  | .deal => (localRule exactDealing).along Frequency.event
  | .repetitions => localRule exactFrequency

def role : Ground → Role
  | .knowledge => .instrument
  | .repetitions => .locus
  | _ => .object

def Hurts (f : Frame) :=
  f.sense = .harm ∧
    (((f.root = .jasInjury ∨ f.root = .jasStrike ∨ f.root = .natCuradi ∨ f.root = .krath) ∧
      f.radicalVowel = some 'ā') ∨ f.root = .pis ∨
      (f.root = .han ∧ (f.preverbs = ["ni"] ∨ f.preverbs = ["pra"] ∨
       f.preverbs = ["ni","pra"] ∨ f.preverbs = ["pra","ni"])))

def Basis (x : Frequency) : Ground → Prop
  | .knowledge => x.event.root = .jna ∧ x.event.sense ≠ .cognition
  | .memory => x.event.sense = .memory ∨ x.event.root = .day ∨ x.event.root = .is
  | .improvement => x.event.root = .kr ∧ x.event.sense = .impartQuality true
  | .ailment => x.event.sense = .pain ∧ x.event.agent = .stateOrEvent ∧ x.event.root ≠ .jvar
  | .wish => x.event.root = .nath ∧ x.event.sense = .blessing
  | .harm => Hurts x.event
  | .deal => (x.event.root = .vyavahr ∨ x.event.root = .pan) ∧
      (x.event.sense = .wagering ∨ x.event.sense = .trade)
  | .repetitions => x.temporal = true ∧
      (.bound true,x.event.argument.target.predicate) ∈ x.modifiers

def Open (x : Frequency) :=
  Unexpressed x.event.argument ∧ x.event.incorporated = false

def Fits (x : Frequency) (g : Ground) :=
  x.event.argument.target.role = role g ∧ Basis x g

def Applies (x : Frequency) (g : Ground) :=
  Open x ∧ x.event.relational = true ∧ Fits x g

theorem contribution (x : Frequency) (n : Count) (c : Case) (g : Ground) :
    (rule g).allows (canonical x n c) ↔ Applies x g ∧ c = .gen := by
  cases g <;>
    simp only [rule,Test.along,localRule,knowledgeSpec,memorySpec,improvementSpec,
      ailmentSpec,wishSpec,injurySpec,dealingSpec,frequencySpec,canonical,Applies,Fits,
      role,Basis,Hurts,Specific,Open,Reads,B063.readSupIff]
  all_goals simp [and_assoc,and_comm,and_left_comm] <;> intros <;> subst c <;> rfl


def reasons (q : Query Frequency) := grounds.filter fun g => (rule g).accept q
def licensed (q : Query Frequency) := grounds.any fun g => (rule g).accept q

theorem all (g : Ground) : g ∈ grounds := by cases g <;> decide

def specific : Test Frequency where
  accept := licensed
  allows q := ∃ g, (rule g).allows q
  agrees q := by simp [licensed,List.any_eq_true,all,Test.agrees]

theorem reasons_iff (x : Frequency) (n : Count) (c : Case) (g : Ground) :
    g ∈ reasons (canonical x n c) ↔ Applies x g ∧ c = .gen := by
  simp [reasons,all,Test.agrees,contribution]

theorem exact_specific (x : Frequency) (n : Count) (c : Case) :
    specific.allows (canonical x n c) ↔
      Open x ∧ x.event.relational = true ∧ (∃ g, Fits x g) ∧ c = .gen := by
  simp only [specific,contribution,Applies]
  exact ⟨fun ⟨g,⟨p,q,m⟩,v⟩ => ⟨p,q,⟨g,m⟩,v⟩,
    fun ⟨p,q,⟨g,m⟩,v⟩ => ⟨g,⟨p,q,m⟩,v⟩⟩

def free (x : Frequency) :=
  pending x.event.argument && !x.event.incorporated

theorem free_iff (x : Frequency) : free x = true ↔ Open x := by
  simp [free,Open,exactScope.iff_spec]

/-- Outside the transactional rule cluster allow an ordinary case only
for direct construal and an open, unincorporated occurrence. -/
def defaults : Test Frequency where
  accept q := free q.input && !q.input.event.relational &&
    Arguments.ordinary ⟨q.input.event.argument,q.number,q.row,q.affix⟩
  allows q := Open q.input ∧ q.input.event.relational = false ∧
    Reads q (Arguments.row q.input.event.argument.target.role)
  agrees q := by
    by_cases a : Unexpressed q.input.event.argument <;>
      simp [free_iff,Arguments.ordinary_exact,Arguments.Prescribed,Open,a,Reads,and_assoc]

def div : Test Frequency where
  accept q := !q.input.event.incorporated && (Stake.test.along Frequency.event).accept q
  allows q := q.input.event.incorporated = false ∧ (Stake.test.along Frequency.event).allows q
  agrees q := by simp [Test.agrees]

def test := specific.either (div.overrides defaults)

def Direct (x : Frequency) (c : Case) :=
  x.event.incorporated = false ∧ Stake.Choice x.event c ∨
    (Open x ∧ x.event.relational = false ∧ ¬DivObject x.event ∧
      c = Arguments.row x.event.argument.target.role)

def Choice (x : Frequency) (c : Case) :=
  (Open x ∧ x.event.relational = true ∧ (∃ g, Fits x g) ∧ c = .gen) ∨ Direct x c

theorem transaction (x : Frequency) (n : Count) (c : Case) :
    div.allows (canonical x n c) ↔ x.event.incorporated = false ∧ Stake.Choice x.event c :=
  and_congr_right' (Stake.choice ..)

theorem none_div (x : Frequency) (n : Count) :
    (∀ c, ¬ div.allows (canonical x n c)) ↔
      ¬(x.event.incorporated = false ∧ DivObject x.event) := by
  rw [← not_exists,← Stake.possible x.event n]
  change (¬∃ c, x.event.incorporated = false ∧ Stake.test.allows (canonical x.event n c)) ↔ _
  rw [exists_and_left]

theorem direct (x : Frequency) (n : Count) (c : Case) :
    (div.overrides defaults).allows (canonical x n c) ↔ Direct x c := by
  rw [Test.priority,transaction,none_div,Direct]
  refine or_congr Iff.rfl ?_
  simp only [defaults,reads_iff]
  change (_ ∧ Open x ∧ x.event.relational = false ∧ _) ↔ _
  by_cases v : x.event.incorporated = false <;>
    simp [v,Open,canonical,and_assoc,and_comm,and_left_comm]

-- connects: Panini.Whole.Stake | Panini.Whole.Arguments | choice | Keep relational grounds separate from the transactional exceptions and otherwise use the ordinary role case.
theorem choice (x : Frequency) (n : Count) (c : Case) :
    test.plan.permits x n c ↔ Choice x c :=
  or_congr (exact_specific x n c) (direct x n c)

end Panini.Whole.Related
