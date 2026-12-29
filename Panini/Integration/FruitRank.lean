import Panini.Fruit
import Panini.FruitAgreement

/-!
# Exact remaining work in the neuter nominative fragment

One unit is a successful call to `Fruit.step`. A step may group several
sūtras, and a change of grammatical designation also counts. The results
apply to every value of `Fruit.State`, including combinations unreachable
from a noun. Terminal means only that this step function has no successor.
It does not certify a Sanskrit word or termination of a larger grammar.
-/

namespace Panini.Integration.FruitRank

open Fruit

/-- Residual length computed from the current boundary alone, without
running the machine. An inserted nasal leaves at most one step. -/
def rank : State → Nat
  | ⟨.a, false, .pending .plural⟩ => 6
  | ⟨.a, false, .jas⟩ => 5
  | ⟨.a, false, .pending .dual⟩ | ⟨.a, false, .shortShi⟩ => 4
  | ⟨.a, false, .pending .singular⟩ | ⟨.a, false, .au⟩ | ⟨.a, false, .shortI⟩ => 3
  | ⟨.a, false, .su⟩ | ⟨.a, false, .longShi⟩ | ⟨.a, false, .strongI⟩ => 2
  | ⟨.a, false, .am⟩ | ⟨.a, false, .longI⟩ | ⟨.a, true, .strongI⟩ => 1
  | _ => 0

/-- Check the recurrence directly against all branches of the actual step. -/
theorem rank_eq (s : State) :
    rank s = ((step s).map fun p => rank p.2 + 1).getD 0 := by
  rcases s with ⟨v, b, e⟩
  cases e with
  | pending n => cases n <;> cases v <;> cases b <;> rfl
  | _ => cases v <;> cases b <;> rfl

theorem rank_step {s t : State} {r : Rule} (h : step s = some (r, t)) :
    rank s = rank t + 1 := by
  rw [rank_eq s, h]
  rfl

theorem decreases {s t : State} {r : Rule} (h : step s = some (r, t)) :
    rank t < rank s := by
  rw [rank_step h]
  exact Nat.lt_succ_self _

theorem rank_zero_iff (s : State) : rank s = 0 ↔ step s = none := by
  rw [rank_eq s]
  cases step s <;> simp

theorem rank_le_six (s : State) : rank s ≤ 6 := by
  unfold rank
  split <;> decide

theorem rank_six_iff (s : State) : rank s = 6 ↔ s = start .plural := by
  constructor
  · unfold rank
    split <;> simp [start]
  · rintro rfl
    rfl

/-- There is no infinite path even if its rule labels are supplied by
an arbitrary external scheduler. -/
theorem no_infinite (path : Nat → State)
    (h : ∀ i, ∃ r, step (path i) = some (r, path (i + 1))) : False := by
  have balance (i : Nat) : rank (path i) + i = rank (path 0) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      obtain ⟨r, hr⟩ := h i
      rw [rank_step hr] at ih
      omega
  have := balance (rank (path 0) + 1)
  omega

/-! ## Valid prefixes and complete derivations -/

/-- Check every rule and destination, and return the residual state even
when it can still step. An invalid transition rejects the whole trace. -/
def replay : State → Trace → Option State
  | s, [] => some s
  | s, e :: es => if step s = some e then replay e.2 es else none

theorem complete_iff_replay (s : State) (xs : Trace) :
    complete s xs = true ↔ ∃ t, replay s xs = some t ∧ step t = none := by
  induction xs generalizing s with
  | nil => simp [replay, complete]
  | cons e es ih =>
    by_cases h : step s = some e
    · simp [replay, complete, h, ih]
    · simp [replay, complete, h]

/-- A successful replay must be the canonical run of exactly its length.
Its length and the work still needed sum to the initial rank. -/
theorem replay_spec {s t : State} {xs : Trace} (h : replay s xs = some t) :
    xs = run xs.length s ∧ rank s = xs.length + rank t := by
  induction xs generalizing s with
  | nil =>
    simp [replay] at h
    subst t
    simp [run]
  | cons e es ih =>
    obtain ⟨r, u⟩ := e
    simp only [replay] at h
    split at h
    · rename_i hu
      obtain ⟨path, balance⟩ := ih h
      constructor
      · simp only [List.length_cons, run, hu, List.cons.injEq, true_and]
        exact path
      · rw [rank_step hu, balance, List.length_cons]
        omega
    · contradiction

/-- The same endpoint convention as `Fruit.form` for a possibly empty run. -/
def endpoint (s : State) (xs : Trace) : State :=
  (xs.getLast?.map Prod.snd).getD s

theorem endpoint_cons (s : State) (e : Rule × State) (es : Trace) :
    endpoint s (e :: es) = endpoint e.2 es := by
  cases es <;> rfl

def advance (fuel : Nat) (s : State) : State := endpoint s (run fuel s)

theorem run_spec (fuel : Nat) (s : State) :
    replay s (run fuel s) = some (advance fuel s) ∧
    rank (advance fuel s) = rank s - fuel := by
  induction fuel generalizing s with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    cases h : step s with
    | none => simp [advance, run, h, replay, endpoint, (rank_zero_iff s).mpr h]
    | some e =>
      obtain ⟨r, t⟩ := e
      simp only [advance, run, h, replay, ↓reduceIte, endpoint_cons, rank_step h,
        Nat.succ_sub_succ_eq_sub]
      exact ih t

theorem residual (fuel : Nat) (s : State) :
    rank (advance fuel s) = rank s - fuel := (run_spec fuel s).2

theorem run_length (fuel : Nat) (s : State) :
    (run fuel s).length = min fuel (rank s) := by
  have h := (replay_spec (run_spec fuel s).1).2
  rw [residual] at h
  omega

theorem terminal_iff (fuel : Nat) (s : State) :
    step (advance fuel s) = none ↔ rank s ≤ fuel := by
  rw [← rank_zero_iff, residual, Nat.sub_eq_zero_iff_le]

theorem complete_run_iff (fuel : Nat) (s : State) :
    complete s (run fuel s) = true ↔ rank s ≤ fuel := by
  rw [complete_iff_replay, (run_spec fuel s).1]
  simp [terminal_iff]

theorem insufficient_iff (fuel : Nat) (s : State) :
    complete s (run fuel s) = false ↔ fuel < rank s := by
  rw [← Bool.not_eq_true, complete_run_iff, Nat.not_le]

theorem uniform_fuel_iff (fuel : Nat) :
    (∀ s, complete s (run fuel s) = true) ↔ 6 ≤ fuel := by
  simp only [complete_run_iff]
  exact ⟨fun h => h (start .plural), fun h s => Nat.le_trans (rank_le_six s) h⟩

/-! ## Uniqueness and resuming an interrupted computation -/

def normal (s : State) : State := advance (rank s) s

theorem normal_terminal (s : State) : step (normal s) = none :=
  (terminal_iff _ _).mpr (Nat.le_refl _)

theorem complete_iff_exact (s : State) (xs : Trace) :
    complete s xs = true ↔ xs = run (rank s) s := by
  have h := (complete_run_iff (rank s) s).mpr (Nat.le_refl _)
  exact ⟨fun hc => complete_unique hc h, fun he => he ▸ h⟩

/-- The only reachable terminal state and the only trace that reaches it.
The existential quantifier over traces in `terminal_unique` below allows
independent witnesses of reachability. -/
theorem terminal_replay_iff (s t : State) (xs : Trace) :
    (replay s xs = some t ∧ step t = none) ↔
      xs = run (rank s) s ∧ t = normal s := by
  constructor
  · rintro ⟨h, ht⟩
    have hc := (complete_iff_replay s xs).mpr ⟨t, h, ht⟩
    have he := (complete_iff_exact s xs).mp hc
    rw [he, (run_spec _ _).1] at h
    exact ⟨he, (Option.some.inj h).symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨(run_spec _ _).1, normal_terminal s⟩

theorem terminal_unique (s t : State) :
    (∃ xs, replay s xs = some t ∧ step t = none) ↔ t = normal s := by
  simp only [terminal_replay_iff]
  simp

theorem replay_append (s : State) (xs ys : Trace) :
    replay s (xs ++ ys) = (replay s xs).bind (fun t => replay t ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons e es ih =>
    by_cases h : step s = some e <;> simp [replay, h, ih]

/-- Even an independently supplied prefix can be resumed without retrying
any earlier step. The concatenation reproduces the exact complete trace. -/
theorem resume_prefix {s t : State} {xs : Trace} (h : replay s xs = some t) :
    xs ++ run (rank t) t = run (rank s) s := by
  apply (complete_iff_exact _ _).mp
  apply (complete_iff_replay _ _).mpr
  refine ⟨normal t, ?_, normal_terminal t⟩
  rw [replay_append, h]
  exact (run_spec _ _).1

theorem resume_run (fuel : Nat) (s : State) :
    run fuel s ++ run (rank s - fuel) (advance fuel s) = run (rank s) s := by
  rw [← residual]
  exact resume_prefix (run_spec fuel s).1

theorem normal_invariant {s t : State} {xs : Trace} (h : replay s xs = some t) :
    normal t = normal s := by
  apply (terminal_unique s _).mp
  refine ⟨xs ++ run (rank t) t, ?_, normal_terminal t⟩
  rw [replay_append, h]
  exact (run_spec _ _).1

/-- Five steps suffice to insert n in the plural. Lengthening remains.
Swapping in the dual's first move fails even as a partial replay. -/
-- coverage: 7.1.72 | replay_controls | The fifth step has inserted n before designated short i in the ordinary neuter a-stem nominative plural.
-- coverage: 6.4.8 | replay_controls | After that insertion the sixth step alone lengthens the penultimate a and completes the modeled plural.
theorem replay_controls :
    let s := start .plural
    let t : State := { nasal := true, ending := .strongI }
    replay s (run 5 s) = some t ∧ complete s (run 5 s) = false ∧
    run 1 t = [(.lengthen, { t with vowel := .longA })] ∧
    complete s (run 6 s) = true ∧ replay s (run 1 (start .dual)) = none := by
  decide

/-! ## How soon can the independent affix selection be checked?

The comparison uses the ordinary neuter input of `FruitAgreement`.
The first two moves attach and replace an ending. A correct affix is
already observable at that point even though the whole form is unfinished.
-/

theorem initial_ranks :
    rank (start .singular) = 3 ∧ rank (start .dual) = 4 ∧
      rank (start .plural) = 6 := by decide

-- connects: Panini.Fruit | Panini.FruitAgreement | affix_iff | The checked replacement list agrees with the independent selector exactly from step two, even for incomplete runs.
-- connects: Panini.Fruit | Panini.Batch.B160 | affix_iff | Compare the direct nominative rewrite of a common neuter short-a stem with every fuel-limited trace.
-- coverage: 7.1.24 | affix_iff | The substitution of am for su in the ordinary short-a neuter singular is observable from the second step.
-- coverage: 7.1.19 | affix_iff | The substitution of śī for au in this neuter dual is observable from the second step.
-- coverage: 7.1.20 | affix_iff | The substitution of śi for jas in this neuter plural is observable from the second step.
theorem affix_iff (w : Batch.B160.Word) (ha : w.getLast? = some 'a')
    (n : Number) (fuel : Nat) :
    Batch.B160.rewriteSup .ordinary ⟨w, .common, true⟩ (FruitAgreement.slot n) =
      FruitAgreement.replacements (run fuel (start n)) ↔ 2 ≤ fuel := by
  rw [(FruitAgreement.complete_agreement w ha n _ (trace_complete n)).2]
  by_cases h : 6 ≤ fuel
  · have hc := (uniform_fuel_iff fuel).mpr h (start n)
    rw [(Fruit.complete_iff n _).mp hc]
    exact iff_of_true rfl (by omega)
  · match fuel with
    | 0 | 1 | 2 | 3 | 4 | 5 => cases n <;> decide
    | _ + 6 => omega

theorem affix_before_completion (w : Batch.B160.Word) (ha : w.getLast? = some 'a')
    (n : Number) :
    Batch.B160.rewriteSup .ordinary ⟨w, .common, true⟩ (FruitAgreement.slot n) =
        FruitAgreement.replacements (run 2 (start n)) ∧
      complete (start n) (run 2 (start n)) = false := by
  refine ⟨(affix_iff w ha n 2).mpr (Nat.le_refl _), ?_⟩
  rw [insufficient_iff]
  cases n <;> decide

end Panini.Integration.FruitRank
