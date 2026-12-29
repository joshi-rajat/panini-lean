import Panini.Conflict

/-!
# Minimal tests for the three-rule model

We use the candidate sets, effects, tie convention and rendering of
`Panini.Conflict`, with the same restrictions on stems and on the stage
of derivation. The tests compare *whole lists* of possible outputs, so
an extra alternative counts as a mismatch. A test list can select any
subset of the four inputs, in any order, even with repetitions. Allowing
the terminal ending `ais` as an extra test does not change the results.
-/

namespace Panini.PriorityStudy

open Conflict Conflict.Rule

/-- Agreement with the reference surface predictions on the selected endings.
The two informative reference forms are supplied by `mantra_priority_iff`. -/
def Matches (tests : List Ending) (p : Priority) : Prop :=
  ∀ u ∈ tests, forms "mantr" p u = forms "mantr" rightFirst u

/-- Recover the strict order from surface observations. No restriction on
the magnitude of the scores or on ties is imposed on the competing policy. -/
def Identifies (tests : List Ending) : Prop :=
  ∀ p, Matches tests p → p lengthen < p raise ∧ p raise < p replace

theorem matches_iff (tests : List Ending) (p : Priority) :
    Matches tests p ↔
      (Ending.bhis ∈ tests → forms "mantr" p .bhis = [some "mantraiḥ"]) ∧
      (Ending.bhyas ∈ tests → forms "mantr" p .bhyas = [some "mantrebhyaḥ"]) := by
  have ref := (mantra_priority_iff rightFirst).mpr ((priority_iff _).mp right_fits)
  constructor
  · intro h
    exact ⟨fun hu => (h _ hu).trans ref.1, fun hu => (h _ hu).trans ref.2⟩
  · rintro ⟨h₁, h₂⟩ u hu
    cases u with
    | bhis => exact (h₁ hu).trans ref.1.symm
    | bhyas => exact (h₂ hu).trans ref.2.symm
    | bhyam => rw [forms, forms, (controls p).1, (controls rightFirst).1]
    | su => rw [forms, forms, (controls p).2, (controls rightFirst).2]
    | ais => rfl

-- coverage: 7.1.9 | identifies_iff | In the short-a fragment, unique mantraiḥ forces bhis replacement above both stem operations.
-- coverage: 7.3.102 | identifies_iff | Given the three modeled rules and unique mantrebhyaḥ, short-a lengthening ranks below raising.
-- coverage: 7.3.103 | identifies_iff | With fixed scores in this fragment, the two unique target forms place raising between lengthening and replacement.
/-- Exactly two distinct endings are required. Any collection omitting
one of them admits an incorrect ranking, even with all controls included. -/
theorem identifies_iff (tests : List Ending) :
    Identifies tests ↔ Ending.bhis ∈ tests ∧ Ending.bhyas ∈ tests := by
  constructor
  · intro h
    constructor
    · apply Classical.byContradiction
      intro missing
      obtain ⟨p, good, bad⟩ := both_needed.2
      apply bad
      apply (priority_iff p).mpr
      apply h
      apply (matches_iff tests p).mpr
      exact ⟨fun hu => absurd hu missing, fun _ => by rw [forms, good]; rfl⟩
    · apply Classical.byContradiction
      intro missing
      obtain ⟨p, good, bad⟩ := both_needed.1
      apply bad
      apply (priority_iff p).mpr
      apply h
      apply (matches_iff tests p).mpr
      exact ⟨fun _ => by rw [forms, good]; rfl, fun hu => absurd hu missing⟩
  · rintro ⟨ha, hb⟩ p h
    obtain ⟨ha', hb'⟩ := (matches_iff tests p).mp h
    exact (mantra_priority_iff p).mp ⟨ha' ha, hb' hb⟩

theorem minimum_tests :
    Identifies [.bhis, .bhyas] ∧ ∀ tests, Identifies tests → 2 ≤ tests.length := by
  refine ⟨(identifies_iff _).mpr (by decide), fun tests h => ?_⟩
  have both := (identifies_iff tests).mp h
  match tests with
  | [] => simp at both
  | [u] => simp at both; cases both.1; cases both.2
  | _ :: _ :: _ => simp

/-! ## What can be learned about an arbitrary ranking? -/

private theorem outcomes_of_forms {p q : Priority} {u : Ending}
    (test : u = .bhis ∨ u = .bhyas)
    (h : forms "mantr" p u = forms "mantr" q u) :
    outcomes p (start u) = outcomes q (start u) := by
  have inj : ∀ x y, (display "mantr" ∘ effect (start u)) x =
      (display "mantr" ∘ effect (start u)) y → x = y := by
    rcases test with rfl | rfl <;> intro x y <;> cases x <;> cases y <;> decide
  simp only [forms, outcomes, List.map_map] at h
  exact congrArg (List.map (effect (start u))) ((List.map_inj_right inj).mp h)

/-- Even without specifying which forms to expect, the same tests suffice
to distinguish every pair of policies that differ anywhere in the model. -/
theorem complete_iff (tests : List Ending) :
    (∀ p q, (∀ u ∈ tests, forms "mantr" p u = forms "mantr" q u) →
      ∀ s, outcomes p s = outcomes q s) ↔
    Ending.bhis ∈ tests ∧ Ending.bhyas ∈ tests := by
  constructor
  · intro h
    apply (identifies_iff tests).mp
    intro p hp
    have same := h p rightFirst hp
    exact (priority_iff p).mp
      ⟨(same _).trans right_fits.1, (same _).trans right_fits.2⟩
  · rintro ⟨a, b⟩ p q h ⟨v, u⟩
    cases v <;> cases u
    · exact outcomes_of_forms (Or.inl rfl) (h _ a)
    · exact outcomes_of_forms (Or.inr rfl) (h _ b)
    · exact (controls p).1.trans (controls q).1.symm
    · exact (controls p).2.trans (controls q).2.symm
    all_goals rfl

/-- At an input stage the three rules have distinct effects. Thus equality
of output lists is equivalent to agreement on which candidates attain the
maximum, including every tie. -/
theorem winners_iff (p q : Priority) (u : Ending) :
    outcomes p (start u) = outcomes q (start u) ↔
      ∀ r ∈ candidates (start u),
        ((∀ t ∈ candidates (start u), p t ≤ p r) ↔
         (∀ t ∈ candidates (start u), q t ≤ q r)) := by
  constructor
  · intro h r hr
    have inj : ∀ t, effect (start u) t = effect (start u) r ↔ t = r := by
      intro t
      cases t <;> cases r <;> simp [effect, start]
    have mem : effect (start u) r ∈ outcomes p (start u) ↔
        effect (start u) r ∈ outcomes q (start u) := by rw [h]
    simpa [outcomes, List.mem_map, inj, hr] using mem
  · intro h
    unfold outcomes
    apply congrArg (List.map _)
    apply List.filter_congr
    intro r hr
    apply Bool.eq_iff_iff.mpr
    simpa only [List.all_eq_true, decide_eq_true_eq] using h r hr

/-- The data reveal the relative order of the two stem rules and the
position of replacement relative to the higher of those two scores. -/
theorem agreement_iff (p q : Priority) :
    (∀ s, outcomes p s = outcomes q s) ↔
      (p lengthen ≤ p raise ↔ q lengthen ≤ q raise) ∧
      (p raise ≤ p lengthen ↔ q raise ≤ q lengthen) ∧
      (max (p lengthen) (p raise) ≤ p replace ↔ max (q lengthen) (q raise) ≤ q replace) ∧
      (p replace ≤ max (p lengthen) (p raise) ↔ q replace ≤ max (q lengthen) (q raise)) := by
  constructor
  · intro h
    have a := (winners_iff p q .bhis).mp (h _)
    have b := (winners_iff p q .bhyas).mp (h _)
    simp [bhis_candidates, bhyas_candidates] at a b
    omega
  · intro h
    apply (complete_iff [.bhis, .bhyas]).mpr (by decide) p q
    intro u hu
    unfold forms
    apply congrArg (List.map _)
    apply (winners_iff p q u).mpr
    simp at hu
    rcases hu with rfl | rfl <;> simp [bhis_candidates, bhyas_candidates] <;> omega

/-- All pairwise score comparisons can be inferred, up to changing the
numerical values assigned to the ranks. -/
def Recoverable (p : Priority) : Prop :=
  ∀ q : Priority, (∀ s, outcomes p s = outcomes q s) →
    ∀ r t, (p r ≤ p t ↔ q r ≤ q t)

/-- The order is identifiable exactly when the two stem operations tie
or replacement is among the winners on `bhis`. Otherwise the relation
between replacement and the losing stem operation is undetermined. -/
theorem recoverable_iff (p : Priority) :
    Recoverable p ↔
      p lengthen = p raise ∨ max (p lengthen) (p raise) ≤ p replace := by
  constructor
  · intro h
    by_cases tie : p lengthen = p raise
    · exact Or.inl tie
    right
    apply Nat.le_of_not_gt
    intro low
    -- Keep the winning stem operation at 2. Give the other 0, and
    -- replacement either 0 or 1. Both rankings give the observed data.
    let alt (k : Nat) : Priority
      | replace => k
      | lengthen => if p lengthen ≤ p raise then 0 else 2
      | raise => if p lengthen ≤ p raise then 2 else 0
    have same (k : Nat) (hk : k < 2) : ∀ s, outcomes p s = outcomes (alt k) s := by
      apply (agreement_iff _ _).mpr
      by_cases hl : p lengthen ≤ p raise <;> simp [alt, hl] <;> omega
    have comp (r : Rule) : alt 0 replace ≤ alt 0 r ↔ alt 1 replace ≤ alt 1 r :=
      (h _ (same 0 (by decide)) replace r).symm.trans (h _ (same 1 (by decide)) replace r)
    have l := comp lengthen
    have r := comp raise
    by_cases hl : p lengthen ≤ p raise <;> simp [alt, hl] at l r
  · intro hp q eq r t
    have same := (agreement_iff _ _).mp eq
    cases r <;> cases t <;> omega

end Panini.PriorityStudy
