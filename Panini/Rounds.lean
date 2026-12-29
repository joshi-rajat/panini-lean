import Panini.RoundAudit
import Panini.Capacity

/-!
# Optimal round counts in the unit-cost reading model

A schedule is a table of occupied time and lane pairs. Constructing the
tables is a separate search problem. The proof checks a left inverse,
precedence and capacity for all proposed assignments. An unlimited-width
lower bound follows from the exact height of the dependency graph.
-/

namespace Panini.Rounds
open Scope ScopeData Capacity RoundAudit RoundData

private theorem allChecks (i : Nat) (hi : i < 3983) :
    (feasibleAt 12 332 small fromSmall i = true ∧
     feasibleAt 188 22 wide fromWide i = true) ∧ earlyAt i = true := by
  have h := Inheritance.every_spec _ RoundAudit.audited i hi
  simpa only [RoundAudit.attest, Bool.and_eq_true] using h

theorem checkedPlan {w t : Nat} (hw : 0 < w) (slot back : Nat → Nat)
    (check : ∀ i, i < 3983 → feasibleAt w t slot back i = true) : Possible w t := by
  have spec (i : Nat) (hi : i < 3983) :
      (slot i < t * w ∧ back (slot i) = i) ∧
      ∀ j ∈ sources i (table i), slot j / w < slot i / w := by
    simpa only [feasibleAt, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.all_eq_true] using check i hi
  refine ⟨⟨fun i => slot i / w, fun i => slot i % w⟩, ?_, ?_, ?_⟩
  · intro i hi
    exact ⟨(Nat.div_lt_iff_lt_mul hw).mpr (spec i hi).1.1, Nat.mod_lt _ hw⟩
  · intro i hi j hj hq hr
    change slot i / w = slot j / w at hq
    change slot i % w = slot j % w at hr
    have e : slot i = slot j := by
      calc
        slot i = w * (slot i / w) + slot i % w := (Nat.div_add_mod _ _).symm
        _ = w * (slot j / w) + slot j % w := by rw [hq,hr]
        _ = slot j := Nat.div_add_mod _ _
    exact (spec i hi).1.2.symm.trans ((congrArg back e).trans (spec j hj).1.2)
  · exact fun i hi => (spec i hi).2

theorem smallPlan : Possible 12 332 :=
  checkedPlan (by decide) small fromSmall (fun i hi => (allChecks i hi).1.1)

theorem widePlan : Possible 188 22 :=
  checkedPlan (by decide) wide fromWide (fun i hi => (allChecks i hi).1.2)

theorem earlyLimit : EarlyBound early := by
  have few (i : Nat) (hi : i < 3983) (hd : depth i < 2) :
      early i < 241 ∧ fromEarly (early i) = i := by
    have e := (allChecks i hi).2
    simpa only [earlyAt, Bool.or_eq_true, decide_eq_true_eq, Nat.not_le.mpr hd,
      false_or, Bool.and_eq_true, beq_iff_eq] using e
  exact ⟨fun i hi hd => (few i hi hd).1, fun i hi hd j hj he eq =>
    (few i hi hd).2.symm.trans ((congrArg fromEarly eq).trans (few j hj he).2)⟩

-- connects: Panini.Capacity | Panini.RoundAudit | twelve_iff | In the one-row-per-job model the total-work lower bound for twelve lanes is attained with every inherited source in an earlier round.
theorem twelve_iff (rounds : Nat) : Possible 12 rounds ↔ 332 ≤ rounds :=
  ⟨twelve_bound, enlarge smallPlan (Nat.le_refl 12)⟩

-- connects: Panini.Capacity | Panini.RoundData | width_iff | The two-round obstruction and the explicit wide schedule give the exact capacity threshold at the graph height.
theorem width_iff (width : Nat) : Possible width 22 ↔ 188 ≤ width :=
  ⟨width_bound earlyLimit, fun h => enlarge widePlan h (Nat.le_refl 22)⟩

-- connects: Panini.Inheritance | Panini.RoundAudit | wide_iff | The chain bound is attained at every capacity of at least 188 simultaneous unit jobs.
theorem wide_iff {width : Nat} (h : 188 ≤ width) (rounds : Nat) :
    Possible width rounds ↔ 22 ≤ rounds :=
  ⟨precedence, enlarge widePlan h⟩

theorem two_hundred (rounds : Nat) : Possible 200 rounds ↔ 22 ≤ rounds :=
  wide_iff (by decide) rounds

end Panini.Rounds
