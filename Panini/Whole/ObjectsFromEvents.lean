import Panini.Whole.Distinguish
import Panini.Certified.Relations

/-!
# From desires and effects to exceptional object cases

This supplies the missing object designation for the unexpressed-object
construction. It takes an analysis of the act with either its ranking
and reference effects, or a second participant and the relation to a
primary theme. The latter roots are outside the motion and hu classes.
-/

namespace Panini.Whole.ObjectsFromEvents
open Batch Cases Nouns Certified.Relations
open Certified.CaseAssignment (Clause Root Performance Wording Register Expression ObjectIn)
open B063 (Case Count)

inductive Evidence where
  | effects (root : Root) (owner : Nat) (rank : Nat → Scale)
      (actual : List (Nat × Nat)) (usual : List Reference)
  | secondary (root : DoubleRoot) (links : List Connection) (earlier : List (Nat × B015.Role))

structure Action where
  scene : B015.Scene
  target : Nat
  grounds : Evidence
  token : Nat := 0
  mode : Performance := .other
  wording : Wording := .finite
  marks : List Expression := []
  register : Register := .speech
  traversed : List Nat := []
  purposes : List (Nat × Nat) := []

def proposed (a : Action) : Target := ⟨a.scene,a.target,[.karman]⟩

def act (a : Action) : Clause :=
  let root := match a.grounds with
    | .effects root _ _ _ _ => root
    | .secondary .. => .other
  ⟨⟨⟨a.token,a.target,.object⟩,a.marks⟩,⟨a.token,root,a.mode,a.wording⟩,
    a.register,a.traversed,a.purposes⟩

def offered (a : Action) : Bool :=
  match a.grounds with
  | .effects _ owner rank actual usual =>
    let aim := Aim.mk (proposed a) owner rank
    wanted aim || incidental ⟨aim,actual,usual⟩
  | .secondary root links earlier => secondObject ⟨proposed a,root,links,earlier⟩

def Mimics (x : Nat) (actual : List (Nat × Nat)) (usual : List Reference) :=
  ∃ effect, (x,effect) ∈ actual ∧ ∃ ref ∈ usual, ∃ y ∈ ref.things,
    (y,effect) ∈ ref.results ∧ 0 < ref.priority y ∧ ∀ z ∈ ref.things, ref.priority z ≤ ref.priority y

def Supported (a : Action) :=
  a.target ∈ a.scene.participants ∧
  match a.grounds with
  | .effects _ owner rank actual usual =>
      Principal a.scene owner ∧
      ((0 < rank owner a.target ∧ ∀ y ∈ a.scene.participants, rank owner y ≤ rank owner a.target) ∨
       (rank owner a.target = 0 ∧ Mimics a.target actual usual))
  | .secondary root links earlier =>
      (∀ r, (a.target,r) ∉ earlier) ∧
      ∃ l ∈ links, l.personOrThing = a.target ∧ l.theme ∈ a.scene.objects ∧
        l.personOrThing ≠ l.theme ∧ Appropriate root l.kind

-- coverage: 1.4.49 | offered_iff | Select a positive maximum relative to the actual principal, allowing ties.
-- coverage: 1.4.50 | offered_iff | A zero-ranked target needs a matching type of effect on a chief goal in a reference event.
-- coverage: 1.4.51 | offered_iff | A secondary object must be unassigned and distinct from a linked theme with the correct relation for its lexical group.
theorem offered_iff (a : Action) : offered a = true ↔ Supported a := by
  unfold offered Supported
  cases a.grounds with
  | effects root owner rank actual usual =>
    simp only [Bool.or_eq_true,exactGoal.iff_spec,exactIncidental.iff_spec,
      wantedSpec,incidentalSpec,Maximal,Parallel,Receives,proposed,Mimics,and_true,
      Nat.pos_iff_ne_zero]
    constructor
    · rintro (⟨p,m,t,b⟩|⟨p,z,u,m⟩)
      · exact ⟨m,p,.inl ⟨t,b⟩⟩
      · exact ⟨m,p,.inr ⟨z,u⟩⟩
    · rintro ⟨m,p,⟨t,b⟩|⟨z,u⟩⟩
      · exact .inl ⟨p,m,t,b⟩
      · exact .inr ⟨p,z,u,m⟩
  | secondary =>
    simp [exactSecondObject.iff_spec,secondSpec,Receives,proposed,and_comm,and_left_comm,and_assoc]

def test : Test Action where
  accept q := offered q.input &&
    Objects.plan.accept ⟨act q.input,q.number,q.row,q.affix⟩
  allows q := Supported q.input ∧
    Objects.plan.allows ⟨act q.input,q.number,q.row,q.affix⟩
  agrees q := by rw [Bool.and_eq_true,offered_iff,Objects.plan.agrees]

def policy : Distinguish.Policy Action where
  rule := test
  assigns a c := Supported a ∧ Objects.Allowed (act a) c
  correct a n c := and_congr_right fun _ => Objects.permission (act a) n c

-- connects: Panini.Certified.Relations | Panini.Whole.Object | complete | The same event and participant feed the object test, the three competing case rules, and the full inflection of either noun family.
theorem complete (s : Bool) (a : Action) (e : Entry) (k : Nat) (w : String)
    (c : Case) (n : Count) :
    (∃ x h, (((c,n),x,h),w) ∈ (grammar test.plan s).run ⟨a,e,k⟩) ↔
    Nominal.Numbered k n ∧ (e,c,n) ∈ Unknown.identify w ∧
    Supported a ∧ Objects.Allowed (act a) c :=
  policy.analysis _ _ _ _ _ _ _

theorem admits (s : Bool) (a : Action) (e : Entry) (k : Nat) :
    (grammar test.plan s).run ⟨a,e,k⟩ ≠ [] ↔
      e.Available ∧ 0 < k ∧ Supported a ∧ Certified.CaseAssignment.Unexpressed (act a).arg := by
  rw [show test = policy.rule from rfl,policy.admits]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨c,u,o,_⟩
    exact ⟨u,o.1⟩
  · rintro ⟨u,m⟩
    have ob : ObjectIn (act a) := ⟨m,rfl,rfl⟩
    by_cases h : Objects.Omitted (act a)
    · exact ⟨.dat,u,ob,.inl ⟨h,rfl⟩⟩
    · exact ⟨.acc,u,ob,.inr ⟨h,.inl rfl⟩⟩

def travel : Action :=
  {scene := ⟨[1,2,3],[(1,2),(1,3)],[],[]⟩,target := 2,
    grounds := .effects .motion 1 (fun _ y => if y = 2 then 2 else 1) [] [],
    mode := .bodily}

def indirect (effect : Nat) : Action :=
  {travel with
    grounds := .effects .other 1 (fun _ _ => 0) [(2,effect)]
      [⟨[3],fun _ => 1,[(3,6)]⟩]}

def secondary (earlier : List (Nat × B015.Role)) : Action :=
  {travel with
    scene := {travel.scene with objects := [3]},
    grounds := .secondary .duh [⟨2,.enablesUse,3⟩] earlier}

theorem controls :
    let words := fun a => (grammar test.plan true).outputs ⟨a,.ordinary "grāma" .masc,1⟩
    words travel = ["grāmam","grāmāya"] ∧
    words {travel with traversed := [2]} = ["grāmam"] ∧
    words {travel with wording := .omitted,purposes := [(4,0)]} = ["grāmāya"] ∧
    words {travel with target := 3} = [] ∧
    words (indirect 6) = ["grāmam"] ∧ words (indirect 5) = [] ∧
    words (secondary [(3,.karman)]) = ["grāmam"] ∧ words (secondary [(2,.apadana)]) = [] := by
  decide +kernel

end Panini.Whole.ObjectsFromEvents
