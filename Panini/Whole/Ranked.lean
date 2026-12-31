import Panini.Integration.Engine
import Panini.Whole.Pass

/-!
# Checking recursive derivations against separate small-step rules

A reference semantics supplies a relation on triples and a final-state
predicate. Neither has access to search depth or the list of moves.
A compiler must prove the exact one-step correspondence *and* that only
legitimate final states stop. Every reference prefix can then be finished
and every path, even an adversarial one, is bounded by the initial rank.
-/

namespace Panini.Whole
open Integration
variable {S R : Type}

structure Rules (S R : Type) where
  step : S → R → S → Prop
  finished : S → Prop

namespace Rules

inductive Complete (d : Rules S R) : S → Engine.Trace S R → S → Prop where
  | done {s} : d.finished s → Complete d s [] s
  | cons {s r t tr u} : d.step s r t → Complete d t tr u → Complete d s ((r,t)::tr) u

inductive Prefix (d : Rules S R) : S → Engine.Trace S R → S → Prop where
  | nil {s} : Prefix d s [] s
  | cons {s r t tr u} : d.step s r t → Prefix d t tr u → Prefix d s ((r,t)::tr) u

theorem Complete.ends {d : Rules S R} {s t tr} (h : d.Complete s tr t) :
    d.Prefix s tr t ∧ d.finished t := by
  induction h with
  | done k => exact ⟨.nil,k⟩
  | cons k _ ih => exact ⟨.cons k ih.1,ih.2⟩

theorem Prefix.append {d : Rules S R} {s t u a b} (h : d.Prefix s a t)
    (h' : d.Complete t b u) : d.Complete s (a ++ b) u := by
  induction h with
  | nil => exact h'
  | cons k _ ih => exact .cons k (ih h')

end Rules

structure Implements (g : Engine.System S R) (d : Rules S R) : Prop where
  moves : ∀ s r t, (r,t) ∈ g.next s ↔ d.step s r t
  stop : ∀ s, g.next s = [] ↔ d.finished s

namespace Implements
variable {g : Engine.System S R} {d : Rules S R}
variable (proof : Implements g d)
include proof

theorem exact_runs (s : S) (a : Engine.Trace S R) (t : S) :
    (a,t) ∈ Engine.runs g s ↔ d.Complete s a t := by
  rw [Engine.mem_runs]
  constructor
  · intro h
    induction h with
    | stop k => exact .done ((proof.stop _).mp k)
    | step k _ ih => exact .cons ((proof.moves _ _ _).mp k) ih
  · intro h
    induction h with
    | done k => exact .stop ((proof.stop _).mpr k)
    | cons k _ ih => exact .step ((proof.moves _ _ _).mpr k) ih

theorem terminates {s r t} (h : d.step s r t) : g.rank t < g.rank s :=
  g.decreases _ _ _ ((proof.moves _ _ _).mpr h)

theorem bound {s a t} (h : d.Prefix s a t) :
    a.length + g.rank t ≤ g.rank s := by
  induction h with
  | nil => simp
  | cons k _ ih =>
    have decrease := proof.terminates k
    rw [List.length_cons]
    omega

theorem acyclic {s a} (h : d.Prefix s a s) : a = [] := by
  have limit := proof.bound h
  apply List.length_eq_zero_iff.mp
  omega

theorem no_infinite_path (states : Nat → S) :
    ¬∀ n, ∃ r, d.step (states n) r (states (n+1)) := by
  intro h
  have limit (n : Nat) : g.rank (states n) + n ≤ g.rank (states 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨r,step⟩ := h n
      have decrease := proof.terminates step
      omega
  have := limit (g.rank (states 0) + 1)
  omega

theorem extend {s a t} (h : d.Prefix s a t) :
    ∃ b u, d.Complete t b u ∧ (a ++ b,u) ∈ Engine.runs g s := by
  obtain ⟨b,u,h'⟩ := Engine.exists_legal g t
  have done := (proof.exact_runs _ _ _).mp (Engine.mem_runs.mpr h')
  exact ⟨b,u,done,(proof.exact_runs _ _ _).mpr (h.append done)⟩

theorem no_early_stop {s} (h : d.finished s) (r : R) (t : S) : ¬d.step s r t := by
  rw [← proof.moves,(proof.stop _).mpr h]
  simp

def asPass (proof : Implements g d) : Pass S (Engine.Trace S R) S where
  accepts _ := True
  allows := d.Complete
  run := Engine.runs g
  checked := proof.exact_runs
  progress s := by
    obtain ⟨a,t,h⟩ := Engine.exists_legal g s
    exact iff_of_true trivial ⟨a,t,(proof.exact_runs _ _ _).mp (Engine.mem_runs.mpr h)⟩

end Implements
end Panini.Whole
