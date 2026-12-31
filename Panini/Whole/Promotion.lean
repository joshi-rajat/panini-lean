import Panini.Whole.Designation

/-!
# Two compulsory changes of role before checking prior expression

Test the base relation in the input graph, reconstructing proposed names
internally. In these readings the more specific assignment replaces the
general one. A mark for the old name does not express the new one.
-/

namespace Panini.Whole.Promotion
open Batch Certified.Relations Designation
open Certified.CaseAssignment (Role)
open B063 (Case Count)

structure Event where
  scene : B015.Scene
  token : Nat
  focus : Nat
  root : Lexeme := .other
  sense : Sense := .other
  preverbs : List String := []
  facts : List Edge := []
  discipline : Bool := false

def Event.atRole (a : Event) (r : B015.Role) : Context :=
  ⟨⟨a.scene,a.focus,[r]⟩,a.token,a.root,a.sense,a.preverbs,a.facts,a.discipline⟩

def Linked (a : Event) (k : Link) :=
  ∃ x, Principal a.scene x ∧ ⟨a.token,x,k,a.focus⟩ ∈ a.facts

structure Change where
  original : Role
  distinct : original ≠ .object
  base : Event → Bool
  replace : Event → Bool
  eligible : Event → Prop
  trigger : Event → Prop
  before : ∀ a, base a = true ↔ eligible a
  after : ∀ a, replace a = true ↔ eligible a ∧ trigger a

namespace Change
variable (p : Change)

def Grants (a : Event) (r : Role) :=
  p.eligible a ∧ ((p.trigger a ∧ r = .object) ∨ (¬p.trigger a ∧ r = p.original))

def plan : Designator Event where
  event := Event.token
  participant := Event.focus
  proposes a r := if p.replace a then r == .object else p.base a && r == p.original
  grants := p.Grants
  correct a r := by
    split
    · rename_i h
      obtain ⟨e,t⟩ := (p.after _).mp h
      simp [Grants,e,t]
    · rename_i h
      rw [p.after] at h
      by_cases e : p.eligible a
      · simp [Grants,p.before,e,show ¬p.trigger a from fun t => h ⟨e,t⟩]
      · simp [Grants,p.before,e]

theorem role_iff (a : Event) (r : Role) (h : p.Grants a r) :
    (r = .object ↔ p.trigger a) ∧ (r = p.original ↔ ¬p.trigger a) := by
  rcases h.2 with ⟨t,rfl⟩|⟨t,rfl⟩ <;> simp [p.distinct,Ne.symm p.distinct,t]

theorem total (s : Bool) (x : Input Event) :
    (derive p.plan s).run x ≠ [] ↔ ready x ∧ p.eligible x.facts := by
  rw [Designation.total]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨r,v⟩
    exact v.1
  · intro k
    by_cases t : p.trigger x.facts
    · exact ⟨.object,k,.inl ⟨t,rfl⟩⟩
    · exact ⟨p.original,k,.inr ⟨t,rfl⟩⟩

theorem fixed (a : Event) (r u : Role) (h : p.Grants a r) (k : p.Grants a u) : r = u := by
  by_cases e : p.trigger a
  · exact ((p.role_iff _ _ h).1.mpr e).trans ((p.role_iff _ _ k).1.mpr e).symm
  · exact ((p.role_iff _ _ h).2.mpr e).trans ((p.role_iff _ _ k).2.mpr e).symm

theorem form (s : Bool) (x : Input Event) (r : Role) (c : Case) (n : Count) (w : String) :
    (∃ y z h, ((r,y,(c,n),z,h),w) ∈ (derive p.plan s).run x) ↔
      p.Grants x.facts r ∧ CaseFor (arg p.plan x r) c ∧ Nominal.Numbered x.count n ∧
        (x.entry,c,n) ∈ Unknown.identify w :=
  inverse p.plan s x r c n w

end Change

def Directed (a : Event) :=
  (a.sense = .anger ∨ a.sense = .injure ∨ a.sense = .envy ∨ a.sense = .denigrate) ∧
    Linked a .resents ∧ a.focus ∈ a.scene.participants

def Prefixed (a : Event) :=
  (a.root = .krudh ∨ a.root = .druh) ∧ a.preverbs ≠ []

def anger : Change where
  original := .recipient
  distinct := by decide
  base a := hostility (a.atRole .sampradana)
  replace a := replaceAnger (a.atRole .karman)
  eligible := Directed
  trigger := Prefixed
  before a := by simp [exactAnger.iff_spec,hostilitySpec,Hostile,By,Receives,
    Event.atRole,Directed,Linked]
  after a := by
    have nonempty : (∃ p ps, a.preverbs = p::ps) ↔ a.preverbs ≠ [] := by
      cases a.preverbs <;> simp
    simp [exactPrefixed.iff_spec,replaceSpec,Hostile,By,Receives,Event.atRole,Directed,
      Linked,Prefixed,nonempty,and_assoc,and_left_comm,and_comm]

def Ground (a : Event) :=
  (∃ x, (Principal a.scene x ∨ x ∈ a.scene.objects) ∧ (x,a.focus) ∈ a.scene.locations) ∧
    a.focus ∈ a.scene.participants

def Local (a : Event) :=
  ((a.root = .shi ∨ a.root = .stha ∨ a.root = .asSit) ∧ a.preverbs.head? = some "adhi") ∨
  (a.root = .vasDwelling ∧ (a.preverbs.head? = some "upa" ∨ a.preverbs.head? = some "anu" ∨
    a.preverbs.head? = some "adhi" ∨ a.preverbs.head? = some "ā"))

def support : Change where
  original := .locus
  distinct := by decide
  base a := locus (a.atRole .adhikarana).target
  replace a := promote [.shi,.stha,.asSit] ["adhi"] (a.atRole .karman) ||
    promote [.vasDwelling] ["upa","anu","adhi","ā"] (a.atRole .karman)
  eligible := Ground
  trigger := Local
  before a := by simp [exactSupport.iff_spec,locusSpec,Support,Receives,Event.atRole,Ground]
  after a := by
    simp only [Bool.or_eq_true,exactPosture.iff_spec,exactResidence.iff_spec,
      postureSpec,resideSpec,Receives,Support,Event.atRole,Ground,Local,and_true]
    constructor
    · rintro (⟨a,b,c,d⟩ | ⟨a,b,c,d⟩)
      · exact ⟨⟨c,d⟩,.inl ⟨a,b⟩⟩
      · exact ⟨⟨c,d⟩,.inr ⟨a,b⟩⟩
    · rintro ⟨⟨c,d⟩,⟨a,b⟩ | ⟨a,b⟩⟩
      · exact .inl ⟨a,b,c,d⟩
      · exact .inr ⟨a,b,c,d⟩

end Panini.Whole.Promotion
