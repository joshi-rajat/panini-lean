import Panini.Certified.Relations
import Panini.Whole.SightRoles

/-!
# Role proposals from one shared event description

The facts describe one token of a Sight action. The caller supplies
participants, dependencies, causal and intention rankings, result
relations and support edges. No designation is supplied. The first
endpoint controls the second on a dependency edge. On a location edge
the first endpoint bears the action at the second. Effects pair a
participant with a result type. References are indexed by action type.

Use Certified.Relations on 1.4.54, 42, 49, 50 and 45. In particular
a reference reading can license an incidental object even if the
current action has no positively ranked goal. Only after computing
object candidates for the active actor do we ask which participants
supply support through a principal or through such an object.

As in DeclParty, reserve the active actor's identity for an agent
mention. The active actor must be independent even when unmentioned.
Other principals may mediate support under 1.4.45. Each positive
proposal is an alternative local analysis. Ties are retained. There
is no claim of simultaneous assignment, lexical plausibility or
automatic recovery of an event from a spelling. No specialized
promotions, recipient or source readings are included.
-/

namespace Panini.Whole.DeclGround

open Batch Certified
open CaseAssignment (Role)

structure Facts where
  event : Nat := 0
  action : Sight.Event := .see
  participants : List Nat := []
  controls : List (Nat × Nat) := []
  locations : List (Nat × Nat) := []
  goals : Nat → Nat → Nat := fun _ _ => 0
  efficacy : Nat → Nat := fun _ => 0
  effects : List (Nat × Nat) := []
  references : Sight.Event → List Relations.Reference := fun _ => []

/-- Deliberately no object field in the input. -/
def scene (f : Facts) : B015.Scene :=
  {participants := f.participants, controls := f.controls, locations := f.locations}

def agent (f : Facts) (a : Nat) : Bool :=
  Relations.agentRun ⟨scene f,a,[.kartr]⟩

def Principal (f : Facts) (a : Nat) :=
  a ∈ f.participants ∧ ∀ b, (b,a) ∉ f.controls

theorem agent_iff (f : Facts) (a : Nat) : agent f a = true ↔ Principal f a := by
  rw [agent,Relations.exactAgent.iff_spec,Relations.agentSpec,and_iff_left rfl]
  rfl

def Highest (f : Facts) (rank : Nat → Nat) (i : Nat) :=
  0 < rank i ∧ ∀ j ∈ f.participants, rank j ≤ rank i

def instrument (f : Facts) (i : Nat) : Bool :=
  Relations.instrument (⟨scene f,i,[.karana]⟩,f.efficacy)

theorem instrument_iff (f : Facts) (i : Nat) :
    instrument f i = true ↔ i ∈ f.participants ∧ Highest f f.efficacy i := by
  simp [instrument,Relations.exactInstrument.iff_spec,Relations.instrumentSpec,
    Relations.Maximal,scene,Highest,Nat.pos_iff_ne_zero]

def aim (f : Facts) (a i : Nat) : Relations.Aim :=
  ⟨⟨scene f,i,[.karman]⟩,a,f.goals⟩

def unintended (f : Facts) (a i : Nat) : Relations.Unintended :=
  ⟨aim f a i,f.effects,f.references f.action⟩

/-- A match must be on the same result type and the bearer in the
reference event must itself be a foremost goal of that event. -/
def Affected (f : Facts) (i : Nat) :=
  ∃ e, (i,e) ∈ f.effects ∧ ∃ r ∈ f.references f.action,
    ∃ b ∈ r.things, (b,e) ∈ r.results ∧ 0 < r.priority b ∧
      ∀ c ∈ r.things, r.priority c ≤ r.priority b

def ObjectBasis (f : Facts) (a i : Nat) :=
  Highest f (f.goals a) i ∨ (f.goals a i = 0 ∧ Affected f i)

def object (f : Facts) (a i : Nat) : Bool :=
  i != a && (Relations.wanted (aim f a i) || Relations.incidental (unintended f a i))

theorem object_iff (f : Facts) (a i : Nat) :
    object f a i = true ↔
      Principal f a ∧ i ∈ f.participants ∧ i ≠ a ∧ ObjectBasis f a i := by
  simp only [object,Bool.and_eq_true,bne_iff_ne,Bool.or_eq_true,
    Relations.exactGoal.iff_spec,Relations.exactIncidental.iff_spec,
    Relations.wantedSpec,Relations.incidentalSpec,Relations.Maximal,Relations.Parallel,
    Relations.Receives,Relations.Principal,aim,unintended,scene,and_true,
    Principal,ObjectBasis,Highest,Affected,Nat.pos_iff_ne_zero]
  constructor
  · rintro ⟨d,⟨h,m,k⟩ | ⟨h,z,e,m⟩⟩
    · exact ⟨h,m,d,.inl k⟩
    · exact ⟨h,m,d,.inr ⟨z,e⟩⟩
  · rintro ⟨h,m,d,k|⟨z,e⟩⟩
    · exact ⟨d,.inl ⟨h,m,k⟩⟩
    · exact ⟨d,.inr ⟨h,z,e,m⟩⟩

def objects (f : Facts) (a : Nat) := f.participants.filter (object f a)

def support (f : Facts) (a i : Nat) : Bool :=
  Relations.locus ⟨{scene f with objects := objects f a},i,[.adhikarana]⟩

def Supported (f : Facts) (a i : Nat) :=
  ∃ b, (Principal f b ∨ (b ∈ f.participants ∧ b ≠ a ∧ ObjectBasis f a b)) ∧
    (b,i) ∈ f.locations

theorem support_iff (f : Facts) (a i : Nat) (h : Principal f a) :
    support f a i = true ↔ i ∈ f.participants ∧ Supported f a i := by
  have found (b : Nat) :
      b ∈ objects f a ↔ b ∈ f.participants ∧ b ≠ a ∧ ObjectBasis f a b := by
    simp [objects,object_iff,h]
  rw [support,Relations.exactSupport.iff_spec]
  simp only [Relations.locusSpec,Relations.Support,Relations.Receives,scene,
    and_true,found,Supported,Relations.Principal,Principal]
  exact and_comm

def offers (f : Facts) (a i : Nat) (r : Role) : Bool :=
  agent f a && match r with
    | .agent => i == a
    | .object => object f a i
    | .instrument => i != a && instrument f i
    | .locus => i != a && support f a i
    | .recipient | .source => false

def Grants (f : Facts) (a i : Nat) (r : Role) :=
  Principal f a ∧ i ∈ f.participants ∧
    match r with
    | .agent => i = a
    | .object => i ≠ a ∧ ObjectBasis f a i
    | .instrument => i ≠ a ∧ Highest f f.efficacy i
    | .locus => i ≠ a ∧ Supported f a i
    | .recipient | .source => False

theorem exact (f : Facts) (a i : Nat) (r : Role) :
    offers f a i r = true ↔ Grants f a i r := by
  unfold offers Grants
  rw [Bool.and_eq_true,agent_iff]
  apply and_congr_right
  intro h
  cases r with
  | agent =>
    rw [beq_iff_eq]
    exact ⟨fun e => ⟨e.symm ▸ h.1,e⟩,And.right⟩
  | _ => simp [object_iff,instrument_iff,support_iff f a i h,h,and_left_comm,and_assoc]

theorem controller {f : Facts} {a i : Nat} {r : Role} (h : Grants f a i r) :
    i = a ↔ r = .agent := by
  have t := h.2.2
  cases r <;> simp_all

theorem principal {f : Facts} {a i : Nat} {r : Role} (h : Grants f a i r) :
    Principal f a := h.1

theorem participant {f : Facts} {a i : Nat} {r : Role} (h : Grants f a i r) :
    i ∈ f.participants := h.2.1


/-- Enumerate local alternatives, without choosing a winner among
independently motivated proposals. -/
def roles (f : Facts) (a i : Nat) : List Role :=
  [Role.agent,.object,.instrument,.locus].filter (offers f a i)

theorem roles_iff (f : Facts) (a i : Nat) (r : Role) :
    r ∈ roles f a i ↔ Grants f a i r := by
  rw [roles,List.mem_filter,exact]
  cases r <;> simp [Grants]

theorem objects_iff (f : Facts) (a i : Nat) :
    i ∈ objects f a ↔ Grants f a i .object := by
  simp only [objects,List.mem_filter,object_iff,Grants]
  exact ⟨And.right,fun h => ⟨h.2.1,h⟩⟩

/-- The bearer need not be mentioned. If it is not a principal, it
must itself pass the object test under this very actor's ranking. -/
theorem mediated (f : Facts) (a i : Nat) :
    offers f a i .locus = true ↔
      Principal f a ∧ i ∈ f.participants ∧ i ≠ a ∧
        ∃ b, (Principal f b ∨ Grants f a b .object) ∧ (b,i) ∈ f.locations := by
  rw [exact]
  change (Principal f a ∧ i ∈ f.participants ∧ i ≠ a ∧ Supported f a i) ↔ _
  apply and_congr_right
  intro h
  simp only [Supported,Grants,h,true_and]

/-- Without any intended participant and without a principal at this
location, only a parallel effect on a distinct object can license it. -/
theorem incidental_support (f : Facts) (a i : Nat)
    (zero : ∀ b ∈ f.participants, f.goals a b = 0)
    (indirect : ∀ b, (b,i) ∈ f.locations → ¬ Principal f b) :
    offers f a i .locus = true ↔ Principal f a ∧ i ∈ f.participants ∧ i ≠ a ∧
      ∃ b ∈ f.participants, b ≠ a ∧ Affected f b ∧ (b,i) ∈ f.locations := by
  rw [exact]
  change (Principal f a ∧ i ∈ f.participants ∧ i ≠ a ∧ Supported f a i) ↔ _
  constructor
  · rintro ⟨g,m,d,b,h,e⟩
    obtain ⟨p,r,k⟩ := h.resolve_left (indirect b e)
    have z := zero b p
    simp [ObjectBasis,Highest,z] at k
    exact ⟨g,m,d,b,p,r,k,e⟩
  · rintro ⟨g,m,d,b,p,r,k,e⟩
    exact ⟨g,m,d,b,.inr ⟨p,r,.inr ⟨zero b p,k⟩⟩,e⟩

/-- Two tied chief goals, a lower goal, and an unintended bearer of
the result type seen at a chief reference goal. Participant 10 is an
additional independent participant. Identifier 99 is outside the event. -/
def exampleFacts : Facts :=
  { event := 7, action := .see
    participants := [1,2,3,4,5,6,7,8,9,10,11]
    controls := [(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(10,11)]
    locations := [(2,6),(3,7),(4,8),(1,9),(10,11),(1,99)]
    goals := fun a i =>
      if a = 1 then
        if i = 2 ∨ i = 5 then 9 else if i = 4 then 2 else 0
      else if i = 4 then 8 else 0
    efficacy := fun i => if i = 99 then 9 else if i = 3 ∨ i = 6 then 3 else 0
    effects := [(3,42),(4,42),(8,43)]
    references := fun e =>
      if e = .see then [⟨[20,21],id,[(20,43),(21,42)]⟩] else [] }

theorem examples :
    objects exampleFacts 1 = [2,3,5] ∧
    roles exampleFacts 1 1 = [.agent] ∧
    roles exampleFacts 1 3 = [.object,.instrument] ∧
    roles exampleFacts 1 6 = [.instrument,.locus] ∧
    roles exampleFacts 1 7 = [.locus] ∧
    roles exampleFacts 1 9 = [.locus] ∧
    roles exampleFacts 1 11 = [.locus] ∧
    objects exampleFacts 10 = [3,4] ∧
    roles exampleFacts 10 8 = [.locus] := by decide +kernel

theorem controls :
    let cross := {exampleFacts with action := .cross}
    let indifferent := {exampleFacts with goals := fun _ _ => 0}
    roles exampleFacts 1 4 = [] ∧
    roles exampleFacts 1 8 = [] ∧
    roles exampleFacts 1 99 = [] ∧
    roles exampleFacts 2 6 = [] ∧
    roles exampleFacts 99 3 = [] ∧
    roles cross 1 3 = [.instrument] ∧
    roles cross 1 7 = [] ∧
    roles cross 1 6 = [.instrument,.locus] ∧
    objects indifferent 1 = [3,4] ∧
    roles indifferent 1 7 = [.locus] ∧
    roles indifferent 1 8 = [.locus] ∧
    roles {exampleFacts with
      efficacy := fun _ => 1, locations := [(1,1)], goals := fun _ _ => 1} 1 1 = [.agent] := by decide +kernel

end Panini.Whole.DeclGround
