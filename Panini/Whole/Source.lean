import Panini.Whole.RoleContrast
import Panini.Certified.Designations

/-!
# From dependency scope and source evidence to the case ending

A link with a noun as its head does not make the endpoint a participant
in an action. Test the heading against the same token and candidate in
all five branches. The input can contain arbitrary unrelated links,
tracks, facts, intentions and prior expression records.
-/

namespace Panini.Whole.Source
open Batch Designation Certified.Designations
open Certified.Bases (RoleQuery designate danger endurance concealing exactDanger
  exactBurden exactHidden fearSpec burdenSpec unseenSpec)
open Certified.CaseAssignment (Role Unexpressed)
open B063 (Case Count)

inductive Grounds where
  | breakContact (tracks : List Track)
  | hazard (kind : B014.HazardVerb) (pivot : Nat) (facts : List (B014.Fact Nat))
  | burden (para : Bool) (pivot : Nat) (facts : List (B014.Fact Nat))
  | preventAct (checks : List (Nat × Nat × Nat)) (wants : List Intention)
  | hide (pivot : Nat) (facts : List (B014.Fact Nat))

structure Data where
  focus : Focus
  grounds : Grounds

def index : Grounds → Nat
  | .breakContact _ => 14024
  | .hazard .. => 14025
  | .burden .. => 14026
  | .preventAct .. => 14027
  | .hide .. => 14028

def InScope (f : Focus) := (f.participant,Head.action f.action) ∈ f.links

-- coverage: 1.4.23 | scope_iff | Every branch tests a dependency on this action token at the selected participant.
theorem scope_iff (a : Data) : restrict (index a.grounds,a.focus) = true ↔ InScope a.focus := by
  rw [exactDomain.iff_spec]
  cases a.grounds <;> simp [KarakaScope,index,Contributes,InScope]

def query (f : Focus) (v : B014.Verb) (p : Nat) (fs : List (B014.Fact Nat)) : RoleQuery :=
  ⟨⟨f.action,v,p⟩,fs,(f.participant,.apadana)⟩

def test (a : Data) :=
  let f := a.focus
  restrict (index a.grounds,f) &&
  match a.grounds with
  | .breakContact ts => detach ⟨⟨f,[.apadana]⟩,ts⟩
  | .hazard k x fs => designate danger (query f (.hazard k) x fs)
  | .burden p x fs => designate endurance (query f (.ji p) x fs)
  | .preventAct cs is => prevent ⟨⟨f,[.apadana]⟩,cs,is⟩
  | .hide x fs => designate concealing (query f .conceal x fs)

def Supports (a : Data) :=
  let f := a.focus
  InScope f ∧
  match a.grounds with
  | .breakContact ts =>
    ∃ t ∈ ts, t.action = f.action ∧ f.participant ≠ t.mover ∧
      f.participant ∈ t.before ∧ f.participant ∉ t.afterStage
  | .hazard _ p fs => B014.Fact.mk (.action f.action) f.participant .threatens p ∈ fs
  | .burden para p fs => para = true ∧
      B014.Fact.mk (.action f.action) p (.experiences false) f.participant ∈ fs
  | .preventAct cs is =>
    ∃ i ∈ is, i.action = f.action ∧ (∃ y, (f.action,i.actor,y) ∈ cs) ∧ f.participant ∈ i.sought
  | .hide p fs =>
    ∃ saw, B014.Fact.mk (.action f.action) f.participant (.observes true saw) p ∈ fs

-- coverage: 1.4.24 | supports | Loss of contact is relative to a track for this action and a mover distinct from the candidate.
-- coverage: 1.4.25 | supports | Either fear or protection must point back to a threat from the candidate to the pivot.
-- coverage: 1.4.26 | supports | With parā before ji the unbearable experience needs the reverse direction of the hazard fact.
-- coverage: 1.4.27 | supports | The participant sought and the checking act must have a common actor in the same event.
-- coverage: 1.4.28 | supports | The observer the pivot tries to avoid can qualify even if the observer actually sees the pivot.
theorem supports (a : Data) : test a = true ↔ Supports a := by
  unfold test Supports
  simp only [Bool.and_eq_true,scope_iff]
  apply and_congr_right
  intro sc
  have domain : Contributes a.focus a.focus.participant := sc
  cases a.grounds with
  | hazard k => cases k <;> simp [exactDanger.iff_spec,fearSpec,query]
  | _ => simp [exactDeparture.iff_spec,exactPrevent.iff_spec,exactBurden.iff_spec,
      exactHidden.iff_spec,Departure,PreventLaw,Gets,domain,burdenSpec,unseenSpec,query]

def plan : Designator Data where
  event a := a.focus.action
  participant a := a.focus.participant
  proposes a r := test a && r == .source
  grants a r := Supports a ∧ r = .source
  correct a r := by simp [supports]

-- connects: Panini.Certified.Designations | Panini.Certified.Bases | form | Check all five source constructions, then prior expression, grammatical number, case and every pause form across both noun families.
theorem form (s : Bool) (x : Input Data) (n : Count) (w : String)
    (h : Nominal.Numbered x.count n) (free : Unexpressed (arg plan x .source)) :
    Gives plan s x .source w ↔ Supports x.facts ∧ (x.entry,.abl,n) ∈ Unknown.identify w := by
  rw [gives _ _ _ _ _ h]
  have c : row (arg plan x .source) = .abl := ((row_iff _ _).mp (.inl ⟨free,rfl⟩)).symm
  rw [c]
  simp [plan]

end Panini.Whole.Source
