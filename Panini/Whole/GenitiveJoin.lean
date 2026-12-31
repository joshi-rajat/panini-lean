import Panini.Certified.CompoundLimits
import Panini.Whole.Pass

/-!
# Which expressions survive a genitive compound proposal?

The positive proposal, its exclusion and any subsequent restoration
all name the same two occurrences. Following the narrower examples
in Batch.B022, use the obligatory route for an ordinary object with
game/action or livelihood/agent senses. Neither it nor yājakādi
overrides an independent bar from 2.2.10–15. The list of lexical
exceptions is that of the local certificate, including both senses
of bhartṛ in the comparison. No other compound route is tested.
-/

namespace Panini.Whole.GenitiveJoin
open Certified Coordination CompoundLimits

def phrase (g : Gen) := Plan.separate g.pair.ids
def joined (g : Gen) := Plan.join .tatpurusa g.pair.ids
def denied (g : Gen) : Query Gen := ⟨g,.exclude .tatpurusa g.pair.ids⟩
def request (g : Gen) : Query Gen := ⟨g,joined g⟩

def general (g : Gen) := propose .optional (fun _ => true) (request g)

theorem general_iff (g : Gen) : general g = true ↔ Source g := by
  rw [general,exactGeneral.iff_spec]
  exact and_iff_left (.inr rfl)

def bar (g : Gen) :=
  propose .prohibit partitive (denied g) || propose .prohibit restricted (denied g) ||
  propose .prohibit esteem (denied g) || propose .prohibit location (denied g) ||
  propose .prohibit competingObject (denied g) || propose .prohibit agentDependent (denied g)

def Present (g : Gen) :=
  g.formation = .kta .presentMati ∨ g.formation = .kta .presentKnowledge ∨
  g.formation = .kta .presentHonour

def Place (g : Gen) :=
  g.formation = .kta .siteOfIntransitive ∨ g.formation = .kta .siteOfMotion ∨
  g.formation = .kta .siteOfConsumption

def Barred (g : Gen) :=
  (∃ c, g.relation = .group c) ∨ Restricted g ∨ Present g ∨ Place g ∨
  g.relation = .objectWithBothRoles ∨ ((∃ m, g.formation = .aka m) ∧ g.relation = .agent)

theorem bar_iff (g : Gen) (s : Source g) : bar g = true ↔ Barred g := by
  simp only [bar,Bool.or_eq_true,exactSelection.iff_spec,exactSeven.iff_spec,
    exactEsteem.iff_spec,exactLocation.iff_spec,exactCompetition.iff_spec,
    exactAgentDependent.iff_spec,Selection,Seven,Esteem,Location,Competition,
    AgentDependent,Ban,denied,s,Barred,Present,Place,true_and,and_true,or_assoc]

def withheld (g : Gen) :=
  propose .prohibit agentHead (denied g) && !propose .optional yajaka (request g)

def Withheld (g : Gen) :=
  (g.formation = .trc ∨ g.formation = .aka .agent) ∧ ¬Listed g.pair.y.key g.sense

theorem withheld_iff (g : Gen) (s : Source g) : withheld g = true ↔ Withheld g := by
  have p : OptionOf (request g) := .inr rfl
  unfold request at p
  simp only [withheld,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    exactAgentHead.iff_spec,exactRestoration.iff_spec,AgentHead,Restoration,p,
    Ban,denied,request,s,Withheld,true_and,and_true]

def force (g : Gen) :=
  propose .obligatory specialUse (request g) && g.relation == .object &&
   ((g.formation == .aka .action && g.use == .game) ||
    (g.formation == .aka .agent && g.use == .livelihood))

def Forced (g : Gen) :=
  g.relation = .object ∧ ((g.formation = .aka .action ∧ g.use = .game) ∨
    (g.formation = .aka .agent ∧ g.use = .livelihood))

theorem force_iff (g : Gen) (s : Source g) : force g = true ↔ Forced g := by
  simp only [force,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    exactSpecialUse.iff_spec,SpecialUse,Required,request,joined,s,true_and,and_true,
    Forced,and_assoc]
  refine ⟨fun p => p.2.2,fun p => ?_⟩
  have h := p.2
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨⟨_,a⟩,.inl b,p⟩
  · exact ⟨⟨_,a⟩,.inr b,p⟩


def plans (g : Gen) :=
  if general g then
    if bar g then [phrase g]
    else if force g then [joined g]
    else if withheld g then [phrase g]
    else [phrase g,joined g]
  else []

def Allows (g : Gen) (p : Plan) :=
  Source g ∧ ((p = phrase g ∧ (Barred g ∨ ¬Forced g)) ∨
    (p = joined g ∧ ¬Barred g ∧ (Forced g ∨ ¬Withheld g)))

theorem plans_iff (g : Gen) (p : Plan) : p ∈ plans g ↔ Allows g p := by
  by_cases h : Source g
  · simp only [plans,if_pos ((general_iff _).mpr h),Allows,h,true_and]
    split
    · next b => simp [(bar_iff _ h).mp b]
    · next b =>
      have nb := mt (bar_iff _ h).mpr b
      split
      · next f => simp [nb,(force_iff _ h).mp f]
      · next f =>
        have nf := mt (force_iff _ h).mpr f
        split
        · next w => simp [nb,nf,(withheld_iff _ h).mp w]
        · next w => simp [nb,nf,mt (withheld_iff _ h).mpr w]
  · simp [plans,general_iff,Allows,h]

theorem productive (g : Gen) : plans g ≠ [] ↔ Source g := by
  unfold plans
  split
  · next e =>
    have h := (general_iff _).mp e
    repeat' split
    all_goals simp [h]
  · next e => simp [general_iff] at e; simp [e]

theorem unique (g : Gen) : (plans g).Nodup := by
  unfold plans
  repeat' split
  all_goals simp [phrase,joined]

theorem free_iff (g : Gen) :
    phrase g ∈ plans g ↔ Source g ∧ (Barred g ∨ ¬Forced g) := by
  simp [plans_iff,Allows,phrase,joined]

theorem join_iff (g : Gen) :
    joined g ∈ plans g ↔ Source g ∧ ¬Barred g ∧ (Forced g ∨ ¬Withheld g) := by
  simp [plans_iff,Allows,phrase,joined]

theorem blocked (g : Gen) (h : Source g) (b : Barred g) : plans g = [phrase g] := by
  simp [plans,general_iff,h,bar_iff _ h,b]

def stage : Pass Gen Unit Plan where
  accepts := Source
  allows g _ p := Allows g p
  run g := (plans g).map (fun p => ((),p))
  checked := by rintro g ⟨⟩ p; simp [plans_iff]
  progress := by
    intro g
    simp only [← plans_iff,← productive]
    cases plans g <;> simp

end Panini.Whole.GenitiveJoin
