import Panini.Whole.Causee
import Panini.Whole.Parallel
import Panini.Certified.Designations

/-!
# The two parties of an analyzed active causative

Retain the simultaneous names of the instigator. In the active agent
projection, the finite verb expresses this participant as agent. The
causee has the alternative names of 1.4.52–53 when licensed. We compute
the two nominal forms separately at pause. No finite verb or external
sandhi is supplied by this projection.
-/

namespace Panini.Whole.Instigation
open Batch Designation Certified.Designations
open Certified.CaseAssignment (Role Expression)
open Certified.Relations (Principal)
open B063 (Case Count)

structure Event where
  base : Causee.InputData
  mover : Nat
  links : List (Nat × Head)
  incentives : List (Nat × Nat)

def prompt (a : Event) : Prompt :=
  ⟨⟨⟨a.base.token,a.links,a.mover⟩,[.hetu,.kartr]⟩,a.base.prior,a.incentives⟩

def induces (a : Event) :=
  let f : Focus := ⟨a.base.token,a.links,a.base.person⟩
  let code := if a.base.root == .hr || a.base.root == .kr then 14053 else 14052
  instigate (prompt a) && restrict (code,f) && (a.mover != a.base.person) &&
    a.incentives.contains (a.mover,a.base.person)

def Relates (a : Event) :=
  a.mover ≠ a.base.person ∧ (a.mover,a.base.person) ∈ a.incentives ∧
  (a.mover,Head.action a.base.token) ∈ a.links ∧
  (a.base.person,Head.action a.base.token) ∈ a.links

theorem scope (a : Event) (r : Nat) (hr : r = 14052 ∨ r = 14053) :
    restrict (r,⟨a.base.token,a.links,a.base.person⟩) = true ↔
      (a.base.person,Head.action a.base.token) ∈ a.links := by
  rcases hr with rfl|rfl <;> simp [exactDomain.iff_spec,KarakaScope,Contributes]

-- coverage: 1.4.55 | connected | A general instigator of someone must also be linked to the very agent analyzed as causee. Both parties participate in the new event.
theorem connected (a : Event) (principal : Principal a.base.prior a.base.person) :
    induces a = true ↔ Relates a := by
  unfold induces
  simp only [Bool.and_eq_true,List.contains_iff,bne_iff_ne,exactCause.iff_spec,
    CauseLaw,prompt,Gets,Contributes,and_true]
  rw [scope a _ (by split <;> simp)]
  constructor
  · rintro ⟨⟨⟨⟨_,m⟩,p⟩,n⟩,k⟩
    exact ⟨n,k,m,p⟩
  · rintro ⟨n,k,m,p⟩
    exact ⟨⟨⟨⟨⟨_,principal.1,k,principal.2⟩,m⟩,p⟩,n⟩,k⟩

def agent : Designator Event where
  event a := a.base.token
  participant a := a.mover
  proposes a r := Causee.initial a.base && induces a && r == .agent
  grants a r := Principal a.base.prior a.base.person ∧ Relates a ∧ r = .agent
  correct a r := by
    by_cases h : Principal a.base.prior a.base.person
    · simp [Causee.initial_iff,h,connected a h]
    · simp [Causee.initial_iff,h]

structure Pair where
  event : Event
  first : Nouns.Entry
  firstCount : Nat
  second : Nouns.Entry
  secondCount : Nat

def marks (a : Event) : List Expression :=
  [⟨⟨a.base.token,a.mover,.agent⟩,some .ting⟩]

def left (p : Pair) : Input Event := ⟨p.event,marks p.event,p.first,p.firstCount⟩
def right (p : Pair) : Input Causee.InputData :=
  ⟨p.event.base,marks p.event,p.second,p.secondCount⟩

def deriveBoth (s : Bool) := (derive agent s).both (derive Causee.plan s) left right

theorem principal {a : Causee.InputData} {r : Role} (h : Causee.Offered a r) :
    Principal a.prior a.person := h.1.2.2

theorem total (s : Bool) (p : Pair) :
    (deriveBoth s).run p ≠ [] ↔
      ready (left p) ∧ ready (right p) ∧ Relates p.event ∧ ∃ r, Causee.Offered p.event.base r := by
  rw [← Pass.productive]
  constructor
  · rintro ⟨⟨a,_,_,m,_⟩,b,r,h⟩
    exact ⟨a,b,m,r,h⟩
  · rintro ⟨a,b,m,r,h⟩
    exact ⟨⟨a,.agent,principal h,m,rfl⟩,b,r,h⟩

theorem first_case (p : Pair) : row (arg agent (left p) .agent) = .nom := by
  simp [row,Certified.CaseAssignment.pending,Certified.CaseAssignment.discharge,
    left,marks,arg,agent]

theorem second_case (p : Pair) (r : Role) (m : Relates p.event) :
    row (arg Causee.plan (right p) r) = Arguments.row r := by
  simp [row,Certified.CaseAssignment.pending,Certified.CaseAssignment.discharge,
    right,marks,arg,Causee.plan,m.1,Ne.symm m.1]

abbrev Branch := Nouns.Context Certified.CaseAssignment.Argument × Nouns.Path

def Realizes (s : Bool) (p : Pair) (r : Role) (u v : String) :=
  ∃ x y : Branch, (((.agent,x),(r,y)),(u,v)) ∈ (deriveBoth s).run p

theorem pair (s : Bool) (p : Pair) (r : Role) (u v : String) :
    Realizes s p r u v ↔ Gives agent s (left p) .agent u ∧
      Gives Causee.plan s (right p) r v := by
  simp only [Realizes,deriveBoth,Pass.paired,Gives]
  constructor
  · rintro ⟨⟨a,b⟩,⟨c,d⟩,x,y⟩
    exact ⟨⟨a,b,x⟩,c,d,y⟩
  · rintro ⟨⟨a,b,x⟩,c,d,y⟩
    exact ⟨(a,b),(c,d),x,y⟩

-- connects: Panini.Certified.Designations | Panini.Whole.Causee | finished | Project the same event, its directed inducement and the actual finite expression mark to both case histories.
theorem finished (s : Bool) (p : Pair) (r : Role) (u v : String) (n k : Count)
    (a : Nominal.Numbered p.firstCount n) (b : Nominal.Numbered p.secondCount k) :
    Realizes s p r u v ↔ Relates p.event ∧ Causee.Offered p.event.base r ∧
      (p.first,.nom,n) ∈ Unknown.identify u ∧
      (p.second,Arguments.row r,k) ∈ Unknown.identify v := by
  rw [pair,gives agent s (left p) .agent n a,gives Causee.plan s (right p) r k b,first_case]
  constructor
  · rintro ⟨⟨⟨_,m,_⟩,x⟩,y,z⟩
    rw [second_case p r m] at z
    exact ⟨m,y,x,z⟩
  · rintro ⟨m,y,x,z⟩
    rw [second_case p r m]
    exact ⟨⟨⟨principal y,m,rfl⟩,x⟩,y,z⟩

end Panini.Whole.Instigation
