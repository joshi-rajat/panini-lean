import Std

/-!
# Complete, labelled derivations in a ranked system

A model supplies a finite list of legal next moves at each state, and a natural
number that strictly decreases along every move. These assumptions concern the
model's transition graph. They do not establish that a particular grammar has
the right transitions or that the unrestricted grammar terminates.

The starting state is an input. Every entry in a trace records the rule taken
and the full state reached by that rule, in chronological order. A complete
derivation must end at a state with no moves. If stopping is an alternative to
making a move, the model must represent that option by a move to a final state.
-/

namespace Panini.Integration.Engine

universe u v
variable {S : Type u} {R : Type v}

structure System (S : Type u) (R : Type v) where
  next : S → List (R × S)
  rank : S → Nat
  decreases : ∀ s r t, (r, t) ∈ next s → rank t < rank s

abbrev Trace (S : Type u) (R : Type v) := List (R × S)

/-- Independent inductive specification. Neither rank nor a depth limit enters
the definition of a legal complete derivation. -/
inductive Legal (G : System S R) : S → Trace S R → S → Prop where
  | stop {s} : G.next s = [] → Legal G s [] s
  | step {s r t tr u} :
      (r, t) ∈ G.next s → Legal G t tr u → Legal G s ((r, t) :: tr) u

variable {G : System S R} {s t : S} {tr : Trace S R}

theorem Legal.terminal (h : Legal G s tr t) : G.next t = [] := by
  induction h with
  | stop he => exact he
  | step _ _ ih => exact ih

/-- The rank difference bounds the length of each complete derivation.
The final rank may be positive. -/
theorem Legal.rank_bound (h : Legal G s tr t) : tr.length + G.rank t ≤ G.rank s := by
  induction h with
  | stop => simp
  | step he _ ih =>
    have := G.decreases _ _ _ he
    rw [List.length_cons]
    omega

/-- A bounded depth-first search. Exhausting the budget at a nonterminal
state yields no result. Repeated transitions retain their multiplicities. -/
def explore (G : System S R) (depth : Nat) (s : S) : List (Trace S R × S) :=
  let moves := G.next s
  if moves.isEmpty then [([], s)] else
    match depth with
    | 0 => []
    | d + 1 => moves.flatMap fun e =>
        (explore G d e.2).map fun p => (e :: p.1, p.2)

/-- Return all complete derivations from the supplied starting state. -/
def runs (G : System S R) (s : S) : List (Trace S R × S) :=
  explore G (G.rank s) s

/-- Keep one final state for each derivation, including coincident outcomes. -/
def outcomes (G : System S R) (s : S) : List S := (runs G s).map Prod.snd

/-- Even with too little depth, every listed result is complete and legal.
The only results that can be missing are the longer derivations. -/
theorem mem_explore {d : Nat} :
    (tr, t) ∈ explore G d s ↔ Legal G s tr t ∧ tr.length ≤ d := by
  induction d generalizing s tr with
  | zero =>
    rw [explore]
    constructor
    · intro h
      split at h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
        exact ⟨.stop (List.isEmpty_iff.mp ‹_›), Nat.le_refl _⟩
      · contradiction
    · rintro ⟨hl, hlen⟩
      cases hl with
      | stop he => simp [he]
      | step => simp at hlen
  | succ d ih =>
    rw [explore]
    constructor
    · intro h
      split at h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
        exact ⟨.stop (List.isEmpty_iff.mp ‹_›), Nat.zero_le _⟩
      · obtain ⟨⟨r, u⟩, he, hx⟩ := List.mem_flatMap.mp h
        obtain ⟨⟨tail, z⟩, hr, hp⟩ := List.mem_map.mp hx
        cases hp
        obtain ⟨hl, hd⟩ := ih.mp hr
        exact ⟨.step he hl, Nat.succ_le_succ hd⟩
    · rintro ⟨hl, hlen⟩
      cases hl with
      | stop he => simp [he]
      | @step a r u tail _ he ht =>
        have hn := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem he)
        simp only [hn, Bool.false_eq_true, ↓reduceIte]
        exact List.mem_flatMap.mpr ⟨(r, u), he,
          List.mem_map.mpr ⟨(tail, t), ih.mpr ⟨ht, Nat.le_of_succ_le_succ hlen⟩, rfl⟩⟩

theorem mem_runs : (tr, t) ∈ runs G s ↔ Legal G s tr t := by
  rw [runs, mem_explore]
  exact ⟨And.left, fun h => ⟨h, Nat.le_trans (Nat.le_add_right _ _) h.rank_bound⟩⟩

theorem mem_outcomes : t ∈ outcomes G s ↔ ∃ tr, Legal G s tr t := by
  rw [outcomes, List.mem_map]
  constructor
  · rintro ⟨⟨tr, z⟩, h, rfl⟩
    exact ⟨tr, mem_runs.mp h⟩
  · rintro ⟨tr, h⟩
    exact ⟨(tr, t), mem_runs.mpr h, rfl⟩

/-- Strict decrease excludes every infinite path, including paths that
switch freely among competing rules. -/
theorem no_infinite_path (G : System S R) (states : Nat → S) :
    ¬ ∀ i, ∃ r, (r, states (i + 1)) ∈ G.next (states i) := by
  intro h
  have bound (n : Nat) : n + G.rank (states n) ≤ G.rank (states 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨r, he⟩ := h n
      have := G.decreases _ _ _ he
      omega
  have := bound (G.rank (states 0) + 1)
  omega

/-- Every state admits a complete derivation. Following just the first move
at each branch suffices to construct a witness. -/
theorem exists_legal (G : System S R) (s : S) : ∃ tr t, Legal G s tr t := by
  cases h : G.next s with
  | nil => exact ⟨[], s, .stop h⟩
  | cons e es =>
    obtain ⟨r, u⟩ := e
    have he : (r, u) ∈ G.next s := by rw [h]; exact List.mem_cons_self
    obtain ⟨tail, z, ht⟩ := exists_legal G u
    exact ⟨_, z, .step he ht⟩
termination_by G.rank s
decreasing_by exact G.decreases _ _ _ he

theorem outcomes_nonempty (G : System S R) (s : S) : outcomes G s ≠ [] := by
  obtain ⟨tr, t, h⟩ := exists_legal G s
  exact List.ne_nil_of_mem (mem_outcomes.mpr ⟨tr, h⟩)

theorem terminal_of_rank_zero (hz : G.rank s = 0) : G.next s = [] := by
  cases hs : G.next s with
  | nil => rfl
  | cons e es =>
    obtain ⟨r, u⟩ := e
    have he : (r, u) ∈ G.next s := by rw [hs]; exact List.mem_cons_self
    have := G.decreases _ _ _ he
    omega

private theorem explore_stable {d : Nat} (hd : G.rank s ≤ d) :
    explore G (d + 1) s = explore G d s := by
  induction d generalizing s with
  | zero =>
    have h := terminal_of_rank_zero (Nat.eq_zero_of_le_zero hd)
    rw [explore, explore]
    simp [h]
  | succ d ih =>
    rw [explore, explore]
    split
    · rfl
    · apply congrArg List.flatten
      apply List.map_congr_left
      rintro ⟨r, u⟩ he
      have h := G.decreases _ _ _ he
      exact congrArg (List.map _) (ih (s := u) (by omega))

/-- Increasing depth past the rank preserves the entire list, including
the order and multiplicity of the results. -/
theorem explore_eq_runs {d : Nat} (hd : G.rank s ≤ d) : explore G d s = runs G s := by
  induction hd with
  | refl => rfl
  | step h ih => exact (explore_stable h).trans ih

/-- Unfold a single layer without carrying an unused depth allowance into
the branch computations. -/
theorem runs_eq (G : System S R) (s : S) :
    runs G s = if (G.next s).isEmpty then [([], s)] else
      (G.next s).flatMap fun e =>
        (runs G e.2).map fun p => (e :: p.1, p.2) := by
  rw [← explore_eq_runs (Nat.le_succ (G.rank s)), explore]
  split
  · rfl
  · apply congrArg List.flatten
    apply List.map_congr_left
    rintro ⟨r, u⟩ he
    exact congrArg (List.map _) (explore_eq_runs (Nat.le_of_lt (G.decreases _ _ _ he)))

/-- Project the same ordered list of branches onto their final states. -/
theorem outcomes_eq (G : System S R) (s : S) :
    outcomes G s = if (G.next s).isEmpty then [s] else
      (G.next s).flatMap fun e => outcomes G e.2 := by
  rw [outcomes, runs_eq]
  split
  · rfl
  · simp only [List.map_flatMap, List.map_map, Function.comp_def, outcomes]

/-- List-level determinism counts duplicate moves, even with equal labels. -/
def Deterministic (G : System S R) : Prop := ∀ s, (G.next s).length ≤ 1

private theorem Deterministic.only (hd : Deterministic G) {e : R × S}
    (he : e ∈ G.next s) : G.next s = [e] := by
  have bound := hd s
  cases h : G.next s with
  | nil => rw [h] at he; contradiction
  | cons a xs =>
    rw [h] at bound he
    have hx : xs = [] := by simpa using bound
    subst xs
    rw [List.mem_singleton.mp he]

private theorem Legal.explore_singleton (h : Legal G s tr t) (hd : Deterministic G)
    {d : Nat} (hlen : tr.length ≤ d) : explore G d s = [(tr, t)] := by
  induction h generalizing d with
  | stop he => rw [explore.eq_def]; simp [he]
  | step he _ ih =>
    cases d with
    | zero => simp at hlen
    | succ d =>
      rw [explore]
      simp [hd.only he, ih (Nat.le_of_succ_le_succ hlen)]

theorem Legal.runs_singleton (h : Legal G s tr t) (hd : Deterministic G) :
    runs G s = [(tr, t)] :=
  h.explore_singleton hd (Nat.le_trans (Nat.le_add_right _ _) h.rank_bound)

/-- A deterministic system computes a singleton list, even when the input
has no moves and its only legal trace is empty. -/
theorem deterministic_runs (hd : Deterministic G) (s : S) :
    ∃ tr t, Legal G s tr t ∧ runs G s = [(tr, t)] ∧ outcomes G s = [t] := by
  obtain ⟨tr, t, h⟩ := exists_legal G s
  exact ⟨tr, t, h, h.runs_singleton hd, by rw [outcomes, h.runs_singleton hd]; rfl⟩

theorem Legal.unique (h : Legal G s tr t) (hd : Deterministic G)
    {tr' : Trace S R} {t' : S} (h' : Legal G s tr' t') : tr = tr' ∧ t = t' := by
  have hm := mem_runs.mpr h
  rw [h'.runs_singleton hd] at hm
  exact Prod.mk.inj (List.mem_singleton.mp hm)

/-! ## Executable checks

From a positive number the two moves decrement the number or jump to zero.
They have distinct labels even at 1, where both reach the same state.
-/

private def countdown : System Nat Bool where
  next
    | 0 => []
    | n + 1 => [(false, n), (true, 0)]
  rank := id
  decreases := by
    intro s r t he
    cases s with
    | zero => simp at he
    | succ n =>
      simp at he
      rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp

example : runs countdown 2 =
    [([(false, 1), (false, 0)], 0), ([(false, 1), (true, 0)], 0),
     ([(true, 0)], 0)] := by decide

example : explore countdown 1 2 = [([(true, 0)], 0)] := by decide
example : explore countdown 0 0 = [([], 0)] := by decide

-- A correct first step does not suffice if there are moves left.
example : ¬ Legal countdown 2 [(false, 1)] 1 := by rw [← mem_runs]; decide

-- A terminal destination does not justify using the wrong rule.
example : ¬ Legal countdown 2 [(false, 0)] 0 := by rw [← mem_runs]; decide

end Panini.Integration.Engine
