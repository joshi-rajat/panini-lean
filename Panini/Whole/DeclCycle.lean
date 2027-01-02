import Panini.Whole.DeclFeedback

/-!
# When can the object and location constraints be solved?

Measure the effect of recomputing locations from winning objects.
The actor and all other event data remain fixed. We allow arbitrary
finite support graphs, including directed cycles. The three-cycle
below is an input to the formal model, with no claim about how often
a speaker would intend such an event.
-/

namespace Panini.Whole.DeclCycle
open Certified.CaseAssignment (Role)
open DeclPriority (Profile Proper)
open DeclOrders (Rank winner ranks)
open DeclGround (Facts)
open DeclFeedback (State advance Fixed proposals)

def contest (incidental locus : Bool) : Profile :=
  ⟨false,false,locus,!incidental,incidental⟩

def beats (x : Rank) (u : Bool) := winner x (contest u true) == some Role.object

/-- Both object provisions take precedence over the location provision. -/
def safe (x : Rank) := beats x false && beats x true

theorem eight : (ranks.filter safe).length = 8 := by decide +kernel

private theorem independent : ∀ x ∈ ranks, safe x = true →
    ∀ p ∈ DeclPriority.profiles, ∀ b : Bool,
    (winner x {p with locus := b} == some Role.object) =
      (winner x p == some Role.object) := by
  decide +kernel

/-- After one simultaneous round, membership in the set of winning
objects is independent of every initial guess. A second evaluation of
all labels therefore has the final location evidence. -/
theorem constant (x : Rank) (h : safe x = true) (f : Facts) (a : Nat) (s t : State) :
    advance x f a s = advance x f a t := by
  funext i
  have e := independent x (DeclOrders.all_ranks x) h _ ((DeclPriority.mem _).mpr
    (DeclProfile.proper f a i))
  exact (e (DeclFeedback.site f a s i)).trans (e (DeclFeedback.site f a t i)).symm

theorem solution (x : Rank) (h : safe x = true) (f : Facts) (a : Nat) (s t : State) :
    Fixed x f a s ↔ s = advance x f a t := by
  rw [Fixed,constant x h f a s t,eq_comm]

/-- Use the desired object if it loses to location. Otherwise use
the incidental object. At least one loses in every remaining order. -/
def weak (x : Rank) := beats x false

private theorem reversal : ∀ x ∈ ranks, safe x = false → ∀ b : Bool,
    (winner x (contest (weak x) b) == some Role.object) = !b := by
  decide +kernel

def ring (u : Bool) : Facts where
  participants := [0,1,2,3]
  controls := [(0,1),(0,2),(0,3)]
  locations := [(3,1),(1,2),(2,3)]
  goals := fun a i => if !u && a == 0 && i != 0 then 1 else 0
  effects := if u then [(1,42),(2,42),(3,42)] else []
  references := fun e => if e == .see then [⟨[4,5],id,[(4,41),(5,42)]⟩] else []

private def vec (z a b c : Bool) : State
  | 0 => z
  | 1 => a
  | 2 => b
  | _ => c

private theorem shape : ∀ u z a b c : Bool,
    let p := proposals (ring u) 0 (vec z a b c)
    p 1 = contest u c ∧ p 2 = contest u a ∧ p 3 = contest u b := by
  decide +kernel

theorem cycle (x : Rank) (h : safe x = false) (s : State) :
    let next := advance x (ring (weak x)) 0 s
    next 1 = !s 3 ∧ next 2 = !s 1 ∧ next 3 = !s 2 := by
  have k : proposals (ring (weak x)) 0 s =
      proposals (ring (weak x)) 0 (vec (s 0) (s 1) (s 2) (s 3)) := rfl
  obtain ⟨a,b,c⟩ := shape (weak x) (s 0) (s 1) (s 2) (s 3)
  simp only [advance,k,a,b,c,reversal x (DeclOrders.all_ranks x) h,and_self]

theorem impossible (x : Rank) (h : safe x = false) : ¬∃ s, Fixed x (ring (weak x)) 0 s := by
  rintro ⟨s,e⟩
  have k := cycle x h s
  unfold Fixed at e
  rw [e] at k
  obtain ⟨a,b,c⟩ := k
  rw [c,b,Bool.not_not] at a
  cases z : s 1 <;> simp [z] at a

theorem criterion (x : Rank) :
    (∀ f a, ∃ s, Fixed x f a s) ↔ safe x = true := by
  constructor
  · intro h
    cases e : safe x with
    | true => rfl
    | false => exact False.elim (impossible x e (h _ 0))
  · intro h f a
    exact ⟨_,(solution x h f a _ (fun _ => false)).mpr rfl⟩

/-! ## When does using the set of candidates already suffice?

Even an order with a unique solution may remove a candidate object
in favor of instrument. A different participant can lose the resulting
support edge. This does not require a cycle.
-/

def first (x : Rank) := safe x &&
  (winner x ⟨false,true,false,true,false⟩ == some Role.object) &&
  (winner x ⟨false,true,false,false,true⟩ == some Role.object)

theorem four : (ranks.filter first).length = 4 := by decide +kernel

private theorem always : ∀ x ∈ ranks, first x = true →
    ∀ p ∈ DeclPriority.profiles, (winner x p == some Role.object) =
      (winner DeclOrders.catalog p == some Role.object) := by
  decide +kernel

theorem unaltered (x : Rank) (h : first x = true) (f : Facts) (a : Nat) (s : State) :
    advance x f a s = DeclFeedback.initial f a := by
  rw [← DeclFeedback.retained f a s]
  funext i
  exact always x (DeclOrders.all_ranks x) h _
    ((DeclPriority.mem _).mpr (DeclFeedback.proper ..))

def chain (u : Bool) : Facts where
  participants := [0,1,2]
  controls := [(0,1),(0,2)]
  locations := [(1,2)]
  goals := fun a i => if !u && a == 0 && i == 1 then 1 else 0
  efficacy := fun i => if i == 1 then 1 else 0
  effects := if u then [(1,42)] else []
  references := fun e => if e == .see then [⟨[3,4],id,[(3,41),(4,42)]⟩] else []

def against (x : Rank) := winner x ⟨false,true,false,true,false⟩ == some Role.object

def once (x : Rank) (f : Facts) (a i : Nat) := winner x (DeclProfile.profile f a i)

def finalRole (x : Rank) (f : Facts) (a : Nat) (s : State) (i : Nat) :=
  winner x (proposals f a s i)

private theorem lost : ∀ x ∈ ranks, safe x = true → first x = false →
    let f := chain (against x)
    once x f 0 2 = some .locus ∧
    finalRole x f 0 (advance x f 0 (fun _ => false)) 2 = none := by
  decide +kernel

theorem change (x : Rank) (h : safe x = true) (k : first x = false) :
    let f := chain (against x)
    once x f 0 2 = some .locus ∧ ∀ s, Fixed x f 0 s → finalRole x f 0 s 2 = none := by
  obtain ⟨a,b⟩ := lost x (DeclOrders.all_ranks x) h k
  refine ⟨a,fun s hs => ?_⟩
  rw [(solution x h _ _ s (fun _ => false)).mp hs]
  exact b

def Agrees (x : Rank) := ∀ f a, ∃ s, Fixed x f a s ∧ finalRole x f a s = once x f a

-- connects: Panini.Whole.DeclFeedback | Panini.Whole.DeclOrders | agreement | Exactly the orders with both object grants first preserve the initial outcomes on every event graph.
theorem agreement (x : Rank) : Agrees x ↔ first x = true := by
  constructor
  · intro h
    have g := (criterion x).mp fun f a =>
      let ⟨s,k,_⟩ := h f a
      ⟨s,k⟩
    cases e : first x with
    | true => rfl
    | false =>
      obtain ⟨s,k,b⟩ := h (chain (against x)) 0
      obtain ⟨m,n⟩ := change x g e
      have a := n s k
      rw [b,m] at a
      contradiction
  · intro h f a
    exact ⟨DeclFeedback.initial f a,unaltered x h ..,rfl⟩

end Panini.Whole.DeclCycle
