import Panini.Whole.DeclQuestions
import Panini.Whole.DeclJointPath

/-!
# Can linked observations distinguish more priority orders?

One order governs the simultaneous object and location choices in
every event after a journey and a sighting. Observe only whether any
report survives. A successful report may have arbitrarily many hidden
or alternative analyses of the individual events.
-/

namespace Panini.Whole.DeclJointOrders
open DeclOrders (Rank signature winner five)
open DeclJointPath (build lines)
open DeclChain (Scene)
open DeclPriority (Profile)
open DeclInfer (Input)

variable {x y : Rank} {k m : Nat}

theorem same_lines (h : signature x = signature y) :
    lines x k = lines y m := by
  have eq (s : Scene) (a : Nat) :
      DeclCycle.finalRole x s.roster.facts a = DeclCycle.finalRole y s.roster.facts a := by
    funext u i
    exact (DeclOrders.same ..).mp h _ (DeclFeedback.proper ..)
  funext s
  rw [lines,lines,DeclJoint.effort x k _ _ m]
  unfold DeclJoint.read
  congr 1
  apply List.filter_congr
  rintro ⟨a,zs⟩ _
  apply Bool.eq_iff_iff.mpr
  have next : DeclFeedback.advance x s.roster.facts a =
      DeclFeedback.advance y s.roster.facts a :=
    congrArg (fun f => fun u i => f u i == some Certified.CaseAssignment.Role.object) (eq s a)
  simp only [DeclJoint.accepts_iff,DeclJoint.Joint,DeclFeedback.Fixed,next,eq]

theorem identical (h : signature x = signature y) (q : Input) (b : Bool)
    (s : Scene) (ss : List Scene) : build x k q b s ss = build y m q b s ss := by
  have e : DeclJointPath.table x k q b ss = DeclJointPath.table y m q b ss := by
    induction ss with
    | nil => rfl
    | cons t ts ih =>
      simp only [DeclJointPath.table,ih,DeclJointPath.options,same_lines (k:=k) (m:=m) h]
  simp only [build,DeclJointPath.first,e,same_lines (k:=k) (m:=m) h]

def heard (x : Rank) (q : Input) (b : Bool) (s : Scene) (ss : List Scene) :=
  (build x 1 q b s ss).1 != 0

def text (p : Profile) :=
  if p.instrument then "avatāreṇātrapaśyati" else "avatāretrapaśyati"

def test (p : Profile) : Scene :=
  ⟨{facts := DeclProfile.witness p, pop := fun _ => 1,
    names := fun i => if i == 1 then [.ordinary "avatāra" .masc] else [],
    adverb := VowelScene.plain .place, time := DeclIdentity.now, plan := .free},
    text p⟩

def suite (x : Rank) := five.map fun p => heard x (DeclInfer.trial 4) true (test p) []

/-- A single observed choice for each pair suffices because in that
event exactly one of the two competing provisions wins. -/
def predicted (x : Rank) :=
  five.map fun p => winner x p ==
    some (if p.instrument then .instrument else .locus)

theorem observed : ∀ x ∈ DeclOrders.ranks, suite x = predicted x := by
  decide +kernel

theorem compare : ∀ x ∈ DeclOrders.ranks, ∀ y ∈ DeclOrders.ranks,
    predicted x = predicted y ↔ signature x = signature y := by
  decide +kernel

theorem suite_iff (x y : Rank) : suite x = suite y ↔ signature x = signature y := by
  rw [observed x (DeclOrders.all_ranks x),observed y (DeclOrders.all_ranks y)]
  exact compare x (DeclOrders.all_ranks x) y (DeclOrders.all_ranks y)

def Indistinguishable (x y : Rank) :=
  ∀ q b s ss, heard x q b s ss = heard y q b s ss

theorem classify (x y : Rank) :
    Indistinguishable x y ↔ signature x = signature y := by
  constructor
  · intro h
    apply (suite_iff ..).mp
    exact List.map_congr_left (fun _ _ => h ..)
  · intro h q b s ss
    rw [heard,heard,identical (m := 1) h]

theorem hidden (x y : Rank) :
    Indistinguishable x y ↔
      x = y ∨ (DeclOrders.neighbors x.val = true ∧ x.val.map DeclOrders.exchange = y.val) := by
  rw [classify,DeclOrders.same,DeclOrders.classification]

theorem equivalent (x y : Rank) :
    Indistinguishable x y ↔ DeclResolve.SameText x y := by
  rw [classify,DeclOrders.same,← DeclProbe.classify,DeclResolve.universal]

def infer (x : Rank) := DeclQuestions.fit (suite x)

theorem fit (x : Rank) : Indistinguishable (infer x) x := by
  have e : suite x = DeclQuestions.answers x := by
    rw [observed x (DeclOrders.all_ranks x),DeclQuestions.reduce]
    rfl
  rw [equivalent,infer,e]
  exact DeclQuestions.fit_correct x

theorem lower (t : DeclQuestions.Tree) (h : ∀ x, Indistinguishable (t.ask x) x) :
    5 ≤ t.depth :=
  DeclQuestions.lower t fun x => (equivalent ..).mp (h x)

-- connects: Panini.Whole.DeclQuestions | Panini.Whole.DeclJointPath | transfer | A priority representative recovered from five linked inputs predicts the full indexed analysis at any later length.
theorem transfer (x : Rank) (budget : Nat) (q : Input) (b : Bool)
    (s : Scene) (ss : List Scene) (p : Grammar.Personal.Party) (i : Gomati.Item)
    (u n a : Nat) (xs : List DeclLine.Item) (zs : List DeclStory.Reading) :
    (∃ j rg, (build (infer x) budget q b s ss).2 j = some ((p,⟨i,u,rg⟩,(a,xs)),zs) ∧
        rg.contains n = true) ↔ DeclJointPath.History x q b s ss p i u n a xs zs := by
  rw [identical (m := budget) ((classify ..).mp (fit x)),DeclJointPath.exact]

end Panini.Whole.DeclJointOrders
