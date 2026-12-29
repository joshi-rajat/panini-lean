import Panini.Confluence
import Panini.Priority
import Panini.Grammar.Scheduler

/-!
# Nine observable behaviors of a three-rule priority system

Restrict attention to the four endings and a terminal ending in
Conflict. A tie keeps all winners. We distinguish the number of
different observable policies from the number of numerical rankings
that implement them. The state contains no register or lexical flags.
-/

namespace Panini.Forks
open Conflict Conflict.Rule Integration Confluence

abbrev View := Ordering × Ordering

def view (p : Priority) : View :=
  (compare (p lengthen) (p raise), compare (p replace) (max (p lengthen) (p raise)))

private theorem cmp {a b c d : Nat} :
    compare a b = compare c d ↔ (a ≤ b ↔ c ≤ d) ∧ (b ≤ a ↔ d ≤ c) := by
  simp only [Nat.compare_eq_ite_lt]
  repeat' split
  all_goals simp <;> omega

-- connects: Panini.Priority | Panini.Conflict | view_iff | Two comparisons characterize equality of every predicted outcome list, including ties and terminal states.
theorem view_iff (p q : Priority) :
    view p = view q ↔ ∀ s, outcomes p s = outcomes q s := by
  rw [PriorityStudy.agreement_iff]
  simp only [view,Prod.mk.injEq,cmp]
  omega

def representative (v : View) : Priority
  | .lengthen => if v.1 = .lt then 1 else 2
  | .raise => if v.1 = .gt then 1 else 2
  | .replace => match v.2 with | .lt => 0 | .eq => 2 | .gt => 3

theorem realizes (v : View) : view (representative v) = v := by
  rcases v with ⟨l,r⟩
  cases l <;> cases r <;> decide

def views : List View :=
  let tags := [Ordering.lt,.eq,.gt]
  tags.flatMap fun x => tags.map (Prod.mk x)

-- coverage: 1.4.2 | nine | In the three-rule subsystem arbitrary natural priorities have exactly nine distinct behaviors, distinguished by all predicted state lists.
-- connects: Panini.Priority | Panini.Conflict | nine | Exhibit a unique canonical observational class for every scoring function, with no bound on priority values.
theorem nine :
    views.length = 9 ∧ views.Nodup ∧
    (∀ p, ∃ v ∈ views, ∀ s, outcomes p s = outcomes (representative v) s) ∧
    ∀ u v, (∀ s, outcomes (representative u) s = outcomes (representative v) s) ↔ u = v := by
  refine ⟨by decide,by decide,?_,?_⟩
  · intro p
    have all : ∀ v, v ∈ views := by
      rintro ⟨l,r⟩
      cases l <;> cases r <;> decide
    exact ⟨view p,all _,(view_iff ..).mp (realizes _).symm⟩
  · intro u v
    rw [← view_iff,realizes,realizes]

def best (p : Priority) (s : State) : List Rule :=
  (candidates s).filter fun r => (candidates s).all fun q => p q ≤ p r

def moves (p : Priority) (s : State) : List (Rule × State) :=
  (best p s).map fun r => (r,effect s r)

private theorem step {p : Priority} {s t : State} {r : Rule}
    (h : (r,t) ∈ moves p s) : candidates s ≠ [] ∧ candidates t = [] := by
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp h
  have mem := (List.mem_filter.mp hx).1
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact ⟨List.ne_nil_of_mem mem,terminal_after_one s x mem⟩

def system (p : Priority) : Engine.System State Rule where
  next := moves p
  rank s := if candidates s = [] then 0 else 1
  decreases := by
    intro s r t h
    obtain ⟨before,after⟩ := step h
    simp only [if_neg before,if_pos after,Nat.zero_lt_one]

theorem finished (p : Priority) {s : State} (term : candidates s = []) :
    Engine.outcomes (system p) s = [s] := by
  rw [Engine.outcomes_eq]
  simp [system,moves,best,term]

/-- The one-step model returns no changes at a terminal state. The engine
returns a completed derivation of length zero there. -/
theorem runs (p : Priority) (s : State) :
    Engine.outcomes (system p) s = if outcomes p s = [] then [s] else outcomes p s := by
  rw [Engine.outcomes_eq]
  change (if (moves p s).isEmpty then [s] else
    (moves p s).flatMap (fun e => Engine.outcomes (system p) e.2)) = _
  have flat : (moves p s).flatMap (fun e => Engine.outcomes (system p) e.2) =
      (moves p s).map Prod.snd := by
    rw [List.map_eq_flatMap]
    rw [List.flatMap_def, List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro e he
    exact finished p (step he).2
  rw [flat]
  simp only [moves,best,outcomes,List.map_map,Function.comp_def,List.isEmpty_iff,List.map_eq_nil_iff]


def states : List State :=
  [Vowel.a,.longA,.e].flatMap fun v => [Ending.bhis,.bhyas,.bhyam,.su,.ais].map (State.mk v)

theorem full (s : State) : s ∈ states := by
  rcases s with ⟨v,u⟩
  cases v <;> cases u <;> decide

def decisive (v : View) : Bool := v.1 != .eq && v.2 != .eq

private theorem classification (v : View) :
    ((states.any (bad (system (representative v)) id)) == false) = decisive v ∧
    ((states.any (bad (system (representative v)) (display "mantr"))) == false) = decisive v := by
  rcases v with ⟨l,r⟩
  cases l <;> cases r <;> decide +kernel

private theorem transport {A : Type} (read : State → A) (p : Priority) :
    Unique (system p) read ↔ Unique (system (representative (view p))) read := by
  have eq := (view_iff p (representative (view p))).mp (realizes _).symm
  simp only [Unique, runs, eq]

-- connects: Panini.Priority | Panini.Confluence | determined | Characterize single-valuedness of completed derivations at both state and display level, without any score bound.
-- coverage: 1.4.2 | determined | A unique terminal state on every input and a unique rendered mantra reading on every input both require exactly two strict comparisons in the fixed three-rule model.
theorem determined (p : Priority) :
    (Unique (system p) id ↔ decisive (view p) = true) ∧
    (Unique (system p) (display "mantr") ↔ decisive (view p) = true) := by
  rw [transport id p,transport (display "mantr") p]
  obtain ⟨a,b⟩ := classification (view p)
  rw [← finite_test _ id states full, ← finite_test _ (display "mantr") states full]
  exact ⟨by rw [← a,beq_iff_eq], by rw [← b,beq_iff_eq]⟩

theorem four : (views.filter decisive).length = 4 := by decide

theorem unique_iff (p : Priority) :
    Unique (system p) id ↔
      p lengthen ≠ p raise ∧ p replace ≠ max (p lengthen) (p raise) := by
  rw [(determined p).1]
  simp [view,decisive,Nat.compare_eq_eq]

-- connects: Panini.Confluence | Panini.Conflict | unique_but_wrong | A deterministic result for every input leaves the observed mantra contrast undecided.
theorem unique_but_wrong :
    Unique (system serial) id ∧ ¬Fits serial ∧ Unique (system rightFirst) id ∧ Fits rightFirst := by
  rw [unique_iff,unique_iff]
  exact ⟨by decide,serial_fails,by decide,right_fits⟩


-- coverage: 1.4.2 | only_fit | Of nine observable classes the two desired surface lists admit exactly one class. Numerical priorities within that class need not coincide.
theorem only_fit (p : Priority) :
    (forms "mantr" p .bhis = [some "mantraiḥ"] ∧
     forms "mantr" p .bhyas = [some "mantrebhyaḥ"]) ↔ view p = (.lt,.gt) := by
  rw [mantra_priority_iff]
  simp only [view,Prod.mk.injEq,Nat.compare_eq_lt,Nat.compare_eq_gt]
  omega

open Grammar.Scheduler

-- connects: Panini.Grammar.Scheduler | Panini.Integration.Engine | complete_schedule | A ranked agenda with the resolver's scores returns the unchanged input for an empty agenda and every scheduled effect otherwise.
theorem complete_schedule (policy : Policy) (p : Priority) (s : State) :
    Engine.outcomes (system (effective policy p)) s =
      if schedule policy p s = [] then [s] else schedule policy p s := by
  rw [schedule_exact,runs]

-- connects: Panini.Grammar.Scheduler | Panini.Confluence | local_test | A fork has disjoint sets of terminal readings precisely when the chosen schedule leaves an observable tie somewhere.
theorem local_test (policy : Policy) (p : Priority) :
    (∃ s, BadAt (system (effective policy p)) (display "mantr") s) ↔
      decisive (view (effective policy p)) = false := by
  rw [bad_iff, (determined _).2, Bool.not_eq_true]

end Panini.Forks
