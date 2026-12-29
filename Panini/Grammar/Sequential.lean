import Panini.Integration.Execution
import Panini.Integration.NumberCase

/-!
# Sequential composition of ranked derivations

An endpoint of the first system may have zero, one or many entries into the
second. Zero entries leave an observable blocked endpoint in the left summand.
A right endpoint is a completed second derivation. A separate projection keeps
only successes. The full search retains all states, both kinds of rule labels
and an explicit transition between stages.

No uniform bound on second-stage ranks is required. Each first-stage starting
state has a finite list of possible handoffs. We compute the largest rank on
that list, at the cost of traversing the first search once to set the budget.
-/

namespace Panini.Grammar.Sequential

open Panini.Integration

universe u v w z
variable {S : Type u} {R : Type v} {T : Type w} {Q : Type z}

inductive Label (R : Type v) (Q : Type z) where
  | first (r : R)
  | handoff
  | second (q : Q)
  deriving DecidableEq, Repr

variable (A : Engine.System S R) (B : Engine.System T Q) (J : S → List T)

def moves : S ⊕ T → List (Label R Q × (S ⊕ T))
  | .inl s =>
    if (A.next s).isEmpty then (J s).map fun t => (.handoff, .inr t)
    else (A.next s).map fun e => (.first e.1, .inl e.2)
  | .inr t => (B.next t).map fun e => (.second e.1, .inr e.2)

private def peak (f : T → Nat) : List T → Nat
  | [] => 0
  | x :: xs => max (f x) (peak f xs)

private theorem peak_le {f : T → Nat} {xs : List T} {n : Nat} :
    peak f xs ≤ n ↔ ∀ x ∈ xs, f x ≤ n := by
  induction xs with
  | nil => simp [peak]
  | cons x xs ih => simp [peak, Nat.max_le, ih]

/-- Reserve enough steps for every entry reachable by this particular start. -/
def reserve (s : S) : Nat := peak B.rank ((Engine.outcomes A s).flatMap J)

theorem reserve_mono {s u : S} {r : R} (h : (r, u) ∈ A.next s) :
    reserve A B J u ≤ reserve A B J s := by
  apply peak_le.mpr
  intro t ht
  obtain ⟨x, hx, htx⟩ := List.mem_flatMap.mp ht
  obtain ⟨tr, hl⟩ := Engine.mem_outcomes.mp hx
  have hx' : x ∈ Engine.outcomes A s :=
    Engine.mem_outcomes.mpr ⟨_, .step h hl⟩
  exact peak_le.mp (Nat.le_refl (reserve A B J s)) t
    (List.mem_flatMap.mpr ⟨x, hx', htx⟩)

theorem reserve_handoff {s : S} {t : T} (hs : A.next s = []) (ht : t ∈ J s) :
    B.rank t ≤ reserve A B J s := by
  have hx : s ∈ Engine.outcomes A s := Engine.mem_outcomes.mpr ⟨[], .stop hs⟩
  exact peak_le.mp (Nat.le_refl (reserve A B J s)) t
    (List.mem_flatMap.mpr ⟨s, hx, ht⟩)

def rank : S ⊕ T → Nat
  | .inl s => A.rank s + reserve A B J s + 1
  | .inr t => B.rank t

theorem decreases (x : S ⊕ T) (l : Label R Q) (y : S ⊕ T)
    (h : (l, y) ∈ moves A B J x) : rank A B J y < rank A B J x := by
  cases x with
  | inl s =>
    rw [moves] at h
    split at h
    · rename_i hs
      obtain ⟨t, ht, hp⟩ := List.mem_map.mp h
      cases hp
      have := reserve_handoff A B J (List.isEmpty_iff.mp hs) ht
      simp only [rank]
      omega
    · obtain ⟨⟨r, u⟩, hu, hp⟩ := List.mem_map.mp h
      cases hp
      have hreserve := reserve_mono A B J hu
      have hfirst := A.decreases s r u hu
      simp only [rank]
      omega
  | inr t =>
    rw [moves] at h
    obtain ⟨⟨q, u⟩, hu, hp⟩ := List.mem_map.mp h
    cases hp
    exact B.decreases t q u hu

def compose : Engine.System (S ⊕ T) (Label R Q) where
  next := moves A B J
  rank := rank A B J
  decreases := decreases A B J

/-- A completed first branch contributes either its blocked state or one
ordered list of successes for each candidate handoff. -/
def continueFrom (s : S) : List (S ⊕ T) :=
  if (J s).isEmpty then [.inl s]
  else (J s).flatMap fun t => (Engine.outcomes B t).map Sum.inr

private theorem empty_map {α β : Type _} (f : α → β) (xs : List α) :
    (xs.map f).isEmpty = xs.isEmpty := by cases xs <;> rfl

theorem second_outcomes (t : T) :
    Engine.outcomes (compose A B J) (.inr t) = (Engine.outcomes B t).map Sum.inr := by
  rw [Engine.outcomes_eq (compose A B J), Engine.outcomes_eq B]
  change (if (moves A B J (.inr t)).isEmpty then _ else (moves A B J (.inr t)).flatMap _) = _
  simp only [moves, empty_map, List.flatMap_map]
  split
  · rfl
  · rw [List.map_flatMap]
    apply congrArg List.flatten
    apply List.map_congr_left
    rintro ⟨q, u⟩ hu
    exact second_outcomes u
termination_by B.rank t
decreasing_by exact B.decreases t q u hu

/-- Equality of whole lists keeps the order and multiplicity of every branch,
including a blocked left state for each rejected first-stage derivation. -/
theorem outcomes_compose (s : S) :
    Engine.outcomes (compose A B J) (.inl s) =
      (Engine.outcomes A s).flatMap (continueFrom B J) := by
  rw [Engine.outcomes_eq (compose A B J), Engine.outcomes_eq A]
  change (if (moves A B J (.inl s)).isEmpty then _ else (moves A B J (.inl s)).flatMap _) = _
  by_cases h : (A.next s).isEmpty = true
  · simp only [moves, h, ↓reduceIte, empty_map, List.flatMap_map,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, continueFrom, second_outcomes]
  · simp only [moves, h, Bool.false_eq_true, ↓reduceIte, empty_map, List.flatMap_map,
      List.flatMap_assoc]
    apply congrArg List.flatten
    apply List.map_congr_left
    rintro ⟨r, u⟩ hu
    exact outcomes_compose u
termination_by A.rank s
decreasing_by exact A.decreases s r u hu

theorem blocked_iff (s x : S) :
    .inl x ∈ Engine.outcomes (compose A B J) (.inl s) ↔
      (∃ tr, Engine.Legal A s tr x) ∧ J x = [] := by
  rw [outcomes_compose, List.mem_flatMap, ← Engine.mem_outcomes]
  constructor
  · rintro ⟨u, hu, hx⟩
    unfold continueFrom at hx
    split at hx
    · rename_i he
      obtain rfl := Sum.inl.inj (List.mem_singleton.mp hx)
      exact ⟨hu, List.isEmpty_iff.mp he⟩
    · simp at hx
  · rintro ⟨hx, he⟩
    exact ⟨x, hx, by simp [continueFrom, he]⟩

/-- Retain only branches that complete the second stage. -/
def accepted (s : S) : List T :=
  (Engine.outcomes (compose A B J) (.inl s)).filterMap Sum.getRight?

theorem accepted_exact (s : S) :
    accepted A B J s =
      (Engine.outcomes A s).flatMap fun x => (J x).flatMap (Engine.outcomes B) := by
  rw [accepted, outcomes_compose, List.filterMap_flatMap]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro x _
  unfold continueFrom
  split
  · rename_i he
    simp [List.isEmpty_iff.mp he]
  · simp [List.filterMap_flatMap, List.filterMap_map, Function.comp_def,
      List.filterMap_eq_map']

/-- Relational composition of independent legal derivations. A successful
trace crosses the join exactly at a completed first-stage result. -/
theorem accepted_iff (s : S) (t : T) :
    t ∈ accepted A B J s ↔
      ∃ x y tr₁ tr₂, Engine.Legal A s tr₁ x ∧ y ∈ J x ∧ Engine.Legal B y tr₂ t := by
  rw [accepted_exact, List.mem_flatMap]
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨y, hy, ht⟩ := List.mem_flatMap.mp h
    obtain ⟨tr₁, h₁⟩ := Engine.mem_outcomes.mp hx
    obtain ⟨tr₂, h₂⟩ := Engine.mem_outcomes.mp ht
    exact ⟨x, y, tr₁, tr₂, h₁, hy, h₂⟩
  · rintro ⟨x, y, tr₁, tr₂, h₁, hy, h₂⟩
    exact ⟨x, Engine.mem_outcomes.mpr ⟨tr₁, h₁⟩,
      List.mem_flatMap.mpr ⟨y, hy, Engine.mem_outcomes.mpr ⟨tr₂, h₂⟩⟩⟩

/-! ## A citation checked at the number of a generated nominative

First run the ordinary neuter short-a nominative model from `Execution`.
The string `base` omits the final a. The caller supplies the lexical class
and the assumptions of `Fruit`, including a dental nasal in the plural.
Read number from the generated word. A *separate* technical sup citation
can now be tested for compatibility with that number. We use all seven
rows of the table in `B063`. The question is about a second affix at the
same number. It does not infer case from the nominative surface form.

The underlying sources of these two fragments are documented in `Fruit`
and `NumberCase`, in particular
https://learnsanskrit.org/guide/nominals/a-stems/ and
https://www.learnsanskrit.org/vyakarana/subanta/sup/
-/

open Batch.B063

abbrev CheckState := (Case × Count) ⊕ String

/-- Regenerate the citation from each candidate coordinate. The rule label
keeps its case even when different cases produce identical results. -/
def lookup : Engine.System CheckState Case where
  next
    | .inl cn => [(cn.1, .inr (sup cn.1 cn.2))]
    | .inr _ => []
  rank
    | .inl _ => 1
    | .inr _ => 0
  decreases := by
    intro s c t h
    cases s with
    | inr => simp at h
    | inl cn =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      exact Nat.zero_lt_one

theorem lookup_exact (cn : Case × Count) :
    Engine.outcomes lookup (.inl cn) = [.inr (sup cn.1 cn.2)] := by
  rfl

def candidates (base x : String) (s : Fruit.State) : List CheckState :=
  let observed := (Fruit.readNumber? (base ++ s.tail)).map NumberCase.toCount
  ((readSup x).filter fun cn => observed == some cn.2).map Sum.inl

def checked (base x : String) (n : Fruit.Number) : List CheckState :=
  accepted Execution.system lookup (candidates base x) (Fruit.start n)

-- connects: Panini.Integration.Execution | Panini.Integration.NumberCase | checked_exact | Counting the complete branches after reading a generated word agrees with direct case lookup at the given count.
-- connects: Panini.Fruit | Panini.Batch.B063 | checked_exact | Each compatible coordinate of the independent original affix table regenerates its citation once at the number read from the nominative.
-- coverage: 4.1.2 | checked_exact | At a positive count, retain one result for every case compatible with the separately supplied sup citation.
theorem checked_exact (base x : String) (k : Nat) (n : Fruit.Number)
    (hn : Fruit.number? k = some n) :
    checked base x n = List.replicate (NumberCase.casesFor k x).length (.inr x) := by
  rw [checked, accepted_exact, Engine.outcomes, Execution.runs_exact]
  simp only [List.map_singleton, List.flatMap_singleton]
  have h : Fruit.readNumber? (base ++
      (FruitRank.endpoint (Fruit.start n) (Fruit.trace n)).tail) = Fruit.number? k :=
    (Fruit.readNumber_form base n).trans hn.symm
  simp only [candidates, h, ← NumberCase.number_eq_fruit k, List.flatMap_map,
    lookup_exact, ← List.map_eq_flatMap, NumberCase.casesFor, List.length_map]
  rw [← List.map_const']
  apply List.map_congr_left
  rintro ⟨c, m⟩ hm
  exact congrArg Sum.inr ((readSupIff x c m).mp (List.mem_filter.mp hm).1)

-- coverage: 4.1.2 | checked_ambiguity | The compound search returns several equal citations precisely for the two shared dual names and one shared plural name at compatible counts.
theorem checked_ambiguity (base x : String) (k : Nat) (n : Fruit.Number)
    (hn : Fruit.number? k = some n) :
    1 < (checked base x n).length ↔
      (k = 2 ∧ (x = "bhyām" ∨ x = "os")) ∨ (3 ≤ k ∧ x = "bhyas") := by
  rw [checked_exact base x k n hn, List.length_replicate, NumberCase.ambiguous_iff]

example : checked "phal" "bhyām" .dual = [.inr "bhyām", .inr "bhyām", .inr "bhyām"] := by
  decide

-- Despite equal endpoints, the last rule distinguishes all three analyses.
example : (Engine.runs (compose Execution.system lookup (candidates "phal" "bhyām"))
    (.inl (Fruit.start .dual))).map (fun p => p.1.getLast?.map Prod.fst) =
    [some (.second .instr), some (.second .dat), some (.second .abl)] := by decide

example : checked "phal" "bhyām" .plural = [] := by decide

example : Engine.outcomes (compose Execution.system lookup (candidates "phal" "bhyām"))
    (.inl (Fruit.start .singular)) = [.inl { ending := .m }] := by decide

end Panini.Grammar.Sequential
