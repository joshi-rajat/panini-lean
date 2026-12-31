import Panini.Whole.Ranked

/-!
# A two-stage pass as a ranked transition system

Only admitted inputs are starting states. Every intermediate carries
evidence that it can continue. The concrete labels are a phase name
and the complete resulting state, including the local decisions.
-/

namespace Panini.Whole.Stages
open Integration

inductive Phase where
  | first | second
  deriving DecidableEq

variable {I A M B O : Type}

inductive State (p : Pass I A M) (q : Pass M B O) where
  | start (x : I) (valid : p.accepts x)
  | middle (a : A) (m : M) (valid : q.accepts m)
  | done (a : A) (m : M) (b : B) (o : O)

variable {p : Pass I A M} {q : Pass M B O}

def rank : State p q → Nat
  | .start .. => 2
  | .middle .. => 1
  | .done .. => 0

def next (safe : p.Feeds q) : State p q → List (Phase × State p q)
  | .start x _ => (p.run x).attach.map fun z =>
      (.first,.middle z.val.1 z.val.2 (safe x _ _ ((p.checked _ _ _).mp z.property)))
  | .middle a m _ => (q.run m).map fun z => (.second,.done a m z.1 z.2)
  | .done .. => []

def step : State p q → Phase → State p q → Prop
  | .start x _,.first,.middle a m _ => p.allows x a m
  | .middle a m _,.second,.done a' m' b o => a = a' ∧ m = m' ∧ q.allows m b o
  | _,_,_ => False

def stop : State p q → Prop
  | .done .. => True
  | _ => False

def rules (p : Pass I A M) (q : Pass M B O) : Rules (State p q) Phase := ⟨step,stop⟩

theorem move (safe : p.Feeds q) (s : State p q) (r : Phase) (t : State p q) :
    (r,t) ∈ next safe s ↔ step s r t := by
  cases s with
  | start x hx =>
    cases r <;> cases t <;> simp [next,List.mem_map,step,Subtype.exists,Prod.exists,p.checked]
  | middle a m hm =>
    cases r <;> cases t <;> simp [next,List.mem_map,step,Prod.exists,q.checked]
    exact ⟨by rintro ⟨_,_,h,k,l,rfl,rfl⟩; exact ⟨k,l,h⟩,
      fun z => ⟨_,_,z.2.2,z.1,z.2.1,rfl,rfl⟩⟩
  | done => simp [next,step]

def system (safe : p.Feeds q) : Engine.System (State p q) Phase where
  next := next safe
  rank := rank
  decreases s r t h := by
    rw [move] at h
    cases s <;> cases r <;> cases t <;> simp_all [step,rank]

theorem implements (safe : p.Feeds q) : Implements (system safe) (rules p q) := by
  refine ⟨move safe,?_⟩
  intro s
  change next safe s = [] ↔ stop s
  cases s with
  | start x hx =>
    have u := (p.productive x).mp hx
    simp [next,stop,u]
  | middle a m hm =>
    have u := (q.productive m).mp hm
    simp [next,stop,u]
  | done => simp [next,stop]

theorem done {r : State p q} {tr : Engine.Trace (State p q) Phase}
    {a m b o} (v : (rules p q).Complete (.done a m b o) tr r) :
    tr = [] ∧ r = .done a m b o := by
  cases v with
  | done => exact ⟨rfl,rfl⟩
  | cons h _ => exact False.elim h

theorem second {r : State p q} {tr : Engine.Trace (State p q) Phase}
    {a m hm} (v : (rules p q).Complete (.middle a m hm) tr r) :
    ∃ b o, q.allows m b o ∧ r = .done a m b o ∧ tr = [(.second,r)] := by
  cases v with
  | done h => exact False.elim h
  | @cons _ label t _ _ h k =>
    cases label <;> cases t <;> simp only [rules,step] at h
    all_goals try contradiction
    obtain ⟨rfl,rfl,u⟩ := h
    obtain ⟨rfl,rfl⟩ := done k
    exact ⟨_,_,u,rfl,rfl⟩

def history (p : Pass I A M) (q : Pass M B O) (a : A) (m : M) (h : q.accepts m)
    (b : B) (o : O) : Engine.Trace (State p q) Phase :=
  [(.first,.middle a m h),(.second,.done a m b o)]

theorem full (safe : p.Feeds q) (x : I) (hx : p.accepts x)
    (tr : Engine.Trace (State p q) Phase) (r : State p q) :
    (tr,r) ∈ Engine.runs (system safe) (.start x hx) ↔
    ∃ a m b o, ∃ h : q.accepts m, ((a,m,b),o) ∈ (p.chain q safe).run x ∧
      r = .done a m b o ∧ tr = history p q a m h b o := by
  rw [(implements safe).exact_runs]
  constructor
  · intro v
    cases v with
    | done d => exact False.elim d
    | @cons _ label t _ _ u k =>
      cases label <;> cases t <;> simp only [rules,step] at u
      all_goals try contradiction
      obtain ⟨b,o,f,rfl,rfl⟩ := second k
      exact ⟨_,_,b,o,safe x _ _ u,((p.chain q safe).checked _ _ _).mpr ⟨u,f⟩,rfl,rfl⟩
  · rintro ⟨a,m,b,o,h,k,rfl,rfl⟩
    obtain ⟨u,v⟩ := ((p.chain q safe).checked _ _ _).mp k
    exact .cons u (.cons ⟨rfl,rfl,v⟩ (.done trivial))

theorem trace_length (safe : p.Feeds q) {x : I} {hx : p.accepts x} {tr r}
    (u : (tr,r) ∈ Engine.runs (system safe) (.start x hx)) : tr.length = 2 := by
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := (full _ _ _ _ _).mp u
  rfl

def finish (p : Pass I A M) (q : Pass M B O) (z : (A × M × B) × O) : State p q :=
  .done z.1.1 z.1.2.1 z.1.2.2 z.2

theorem completes (safe : p.Feeds q) (x : I) (hx : p.accepts x) (z : (A × M × B) × O) :
    (∃ tr, (tr,finish p q z) ∈ Engine.runs (system safe) (.start x hx)) ↔
    z ∈ (p.chain q safe).run x := by
  rcases z with ⟨⟨a,m,b⟩,o⟩
  constructor
  · rintro ⟨tr,k⟩
    obtain ⟨_,_,_,_,_,v,e,_⟩ := (full _ _ _ _ _).mp k
    cases e
    exact v
  · intro v
    have u := ((p.chain q safe).checked _ _ _).mp v
    exact ⟨_,(full _ _ _ _ _).mpr ⟨_,_,_,_,safe x _ _ u.1,v,rfl,rfl⟩⟩

end Panini.Whole.Stages
