import Panini.Whole.KharGrammar

/-!
# Four informative kinds of onset

The report for a setting records the admissible marks. The same
question is asked by both k and p before a nonsibilant. The special
breath sounds differ there but membership of the dental result
already distinguishes the two possible behaviors.
-/

namespace Panini.Whole.Khar
open Batch

/-- A representative of each behavior, including both ways of
ordering 35 and 36 when both outrank 34. -/
def representative (s : Behavior) : Rank
  | .dental => 2
  | .breath => if s.special then 1 else 3
  | .hiss =>
    match s.overlap with
    | .bothCluster => 1
    | .bothHiss | .hiss => 0
    | _ => 3
  | .cluster =>
    match s.overlap with
    | .bothHiss => 1
    | .bothCluster | .cluster => 0
    | _ => 3

theorem realized (s : Behavior) : behavior (representative s) = s := by
  obtain ⟨o,v⟩ := s
  cases o <;> cases v <;> rfl

inductive Probe where
  | fixed | cluster | hiss | both | breath
  deriving DecidableEq, Repr

def probe (c : Class) (q : Bool) :=
  match c with
  | .other => Probe.fixed
  | .ordinary => if q then .cluster else .fixed
  | .hiss => if q then .both else .hiss
  | .back | .lip => if q then .cluster else .breath

def question (i : Window) := probe i.cls i.cluster

def report (s : Behavior) : Probe → List Mark
  | .fixed => []
  | .cluster => (atCluster s.overlap).2
  | .hiss => (atHiss s.overlap).2
  | .both => (atBoth s.overlap).2
  | .breath => if s.special then [.keep,.back] else [.dental]

theorem detects (s t : Behavior) (c : Class) (q : Bool) :
    (forecast s c q).2 = (forecast t c q).2 ↔
      report s (probe c q) = report t (probe c q) := by
  cases c <;> cases q <;> first | rfl | simp [forecast,report,probe]
  all_goals cases s.special <;> cases t.special <;> decide

theorem decode (p : B126.Phone) (xs ys : List Mark) :
    xs.map (realize p) = ys.map (realize p) ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => simp
  | cons m ms ih => cases ys <;> simp [recover,ih]

theorem tests (p q : Rank) (i : Window) :
    (grammar p).outputs i = (grammar q).outputs i ↔
      report (behavior p) (question i) = report (behavior q) (question i) := by
  rw [writes,writes,decode,detects]
  rfl


def panels := [Probe.cluster,.hiss,.both,.breath]
def summary (s : Behavior) := panels.map (report s)

theorem different (s t : Behavior) : summary s = summary t ↔ s = t := by
  obtain ⟨o,b⟩ := s
  obtain ⟨v,f⟩ := t
  cases o <;> cases v <;> cases b <;> cases f <;> decide +kernel

def witness : Probe → Window
  | .cluster => ⟨.p .k,some (.p .«ṣ»)⟩
  | .hiss => ⟨.p .«ś»,some (.p .e)⟩
  | .both => ⟨.p .s,some (.p .s)⟩
  | .breath => ⟨.p .p,some (.p .a)⟩
  | .fixed => ⟨.p .t,none⟩

theorem tested (u : Probe) : question (witness u) = u := by cases u <;> rfl

def Equivalent (p q : Rank) := ∀ i, (grammar p).outputs i = (grammar q).outputs i

theorem equivalence (p q : Rank) : Equivalent p q ↔ behavior p = behavior q := by
  constructor
  · intro h
    rw [← different,summary,summary,List.map_inj_left]
    intro u _
    simpa only [tested] using (tests ..).mp (h (witness u))
  · intro e i
    rw [tests,e]

end Panini.Whole.Khar
