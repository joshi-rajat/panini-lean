import Panini.Whole.DeclPriority

/-!
# Which ordinary role proposals can coexist?

Keep the two grounds of karman separate until the designation decision.
The active actor and target are interpreted as in DeclGround. In
particular, support is evaluated on that event's full set of candidate
objects. The active actor's own identifier is reserved for the agent.

The local tests use Certified.Relations on 1.4.42, 45, 49, 50 and 54.
For the converse, a family of events with a single independent actor
realizes every proper profile. The synthetic rankings and reference
event demonstrate compatibility in this model of evidence.
-/

namespace Panini.Whole.DeclProfile
open Certified
open CaseAssignment (Role)
open DeclGround (Facts Principal Grants Highest Affected)
open DeclPriority (Profile Proper)

def profile (f : Facts) (a i : Nat) : Profile where
  agent := DeclGround.offers f a i .agent
  instrument := DeclGround.offers f a i .instrument
  locus := DeclGround.offers f a i .locus
  desired := i != a && Relations.wanted (DeclGround.aim f a i)
  incidental := i != a && Relations.incidental (DeclGround.unintended f a i)

theorem desired_iff (f : Facts) (a i : Nat) :
    (profile f a i).desired = true ↔
      Principal f a ∧ i ∈ f.participants ∧ i ≠ a ∧ Highest f (f.goals a) i := by
  simp only [profile,Bool.and_eq_true,bne_iff_ne,Relations.exactGoal.iff_spec,
    Relations.wantedSpec,Relations.Maximal,Relations.Principal,DeclGround.aim,
    DeclGround.scene,Principal,Highest,Nat.pos_iff_ne_zero,and_true]
  exact ⟨fun ⟨d,p,m,h⟩ => ⟨p,m,d,h⟩,fun ⟨p,m,d,h⟩ => ⟨d,p,m,h⟩⟩

theorem incidental_iff (f : Facts) (a i : Nat) :
    (profile f a i).incidental = true ↔
      Principal f a ∧ i ∈ f.participants ∧ i ≠ a ∧ f.goals a i = 0 ∧ Affected f i := by
  simp only [profile,Bool.and_eq_true,bne_iff_ne,Relations.exactIncidental.iff_spec,
    Relations.incidentalSpec,Relations.Principal,Relations.Parallel,Relations.Receives,
    DeclGround.unintended,DeclGround.aim,DeclGround.scene,Principal,Affected,and_true]
  exact ⟨fun ⟨d,p,z,h,m⟩ => ⟨p,m,d,z,h⟩,fun ⟨p,m,d,z,h⟩ => ⟨d,p,z,h,m⟩⟩

/-- A foremost goal has a positive rank. Incidental participation
requires rank zero even when the same effect is recorded. -/
theorem proper (f : Facts) (a i : Nat) : Proper (profile f a i) := by
  constructor
  · rintro ⟨d,u⟩
    have pos := ((desired_iff ..).mp d).2.2.2.1
    have zero := ((incidental_iff ..).mp u).2.2.2.1
    exact (Nat.ne_of_gt pos) zero
  · intro g
    have h : Grants f a i .agent := (DeclGround.exact ..).mp g
    have eq := (DeclGround.controller h).mpr rfl
    subst i
    simp [profile,DeclGround.offers]

-- connects: Panini.Whole.DeclPriority | Panini.Whole.DeclGround | proposed | The designation candidates preserve every local role alternative with the two sources of karman counted as one role.
theorem proposed (f : Facts) (a i : Nat) (r : Role) :
    DeclPriority.proposed (profile f a i) r = true ↔ Grants f a i r := by
  cases r with
  | agent => exact DeclGround.exact f a i .agent
  | instrument => exact DeclGround.exact f a i .instrument
  | locus => exact DeclGround.exact f a i .locus
  | object =>
    rw [DeclPriority.proposed,Bool.or_eq_true,desired_iff,incidental_iff]
    simp only [Grants,DeclGround.ObjectBasis,and_or_left]
  | recipient | source => simp [DeclPriority.proposed,Grants]

/-! ## A concrete event for each attainable profile -/

def target : Nat := 1

def actor (p : Profile) : Nat := if p.agent then target else 0

/-- A nonagent target depends on the actor. A support edge comes
directly from that actor. In the reference act of seeing, participant
3 outranks 2 and bears effect 42. The current bearer of effect 42
can therefore be an incidental object without any current goal. -/
def witness (p : Profile) : Facts where
  event := 7
  action := .see
  participants := if p.agent then [target] else [0,target]
  controls := if p.agent then [] else [(0,target)]
  locations := if p.locus then [(actor p,target)] else []
  goals := fun a i => if p.desired && a == actor p && i == target then 1 else 0
  efficacy := fun i => if p.instrument && i == target then 1 else 0
  effects := if p.incidental then [(target,42)] else []
  references := fun e => if e == .see then [⟨[2,3],id,[(2,41),(3,42)]⟩] else []

theorem self (p : Profile) : actor p = target ↔ p.agent = true := by
  cases h : p.agent <;> simp [actor,h,target]

theorem participant (p : Profile) : target ∈ (witness p).participants := by
  cases h : p.agent <;> simp [witness,h]

theorem only_principal (p : Profile) (i : Nat) :
    Principal (witness p) i ↔ i = actor p := by
  cases h : p.agent <;> simp [Principal,witness,h,actor,target]
  omega

theorem principal (p : Profile) : Principal (witness p) (actor p) :=
  (only_principal ..).mpr rfl

theorem realizes (p : Profile) (h : Proper p) :
    profile (witness p) (actor p) target = p := by
  revert h
  rcases p with ⟨_|_,_|_,_|_,_|_,_|_⟩ <;> decide +kernel

theorem grants (p : Profile) (h : Proper p) (r : Role) :
    Grants (witness p) (actor p) target r ↔ DeclPriority.proposed p r = true := by
  rw [← proposed,realizes p h]

theorem attainable (p : Profile) :
    (∃ f : Facts, ∃ a i, Principal f a ∧ i ∈ f.participants ∧ profile f a i = p) ↔
      Proper p := by
  constructor
  · rintro ⟨f,a,i,_,_,rfl⟩
    exact proper f a i
  · exact fun h => ⟨witness p,actor p,target,principal p,participant p,realizes p h⟩

/-- Keep the instrument and support evidence fixed. A reference effect
from the lower-ranked bearer or an unrelated action loses the object.
Giving the target a positive maximal goal changes the object source. -/
theorem controls :
    let f := witness ⟨false,true,true,false,true⟩
    profile f 0 target = ⟨false,true,true,false,true⟩ ∧
    profile {f with effects := [(target,41)]} 0 target =
      ⟨false,true,true,false,false⟩ ∧
    profile {f with action := .cross} 0 target = ⟨false,true,true,false,false⟩ ∧
    profile {f with goals := fun _ _ => 1} 0 target = ⟨false,true,true,true,false⟩ ∧
    profile f target target = ⟨false,false,false,false,false⟩ := by
  decide +kernel

end Panini.Whole.DeclProfile
