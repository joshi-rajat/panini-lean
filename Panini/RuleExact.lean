import Std

/-!
An independently specified local rule. A query includes all relevant
input features and, when needed, a proposed outcome. Acceptance means
that the named rule licenses that outcome at this step. Quantifying over
queries includes rejected alternatives. Distinct success and rejection
witnesses exclude constant predicates. This type checks the formal
correspondence, not the philological choice of specification.
-/
namespace Panini

structure RuleExact {Query : Type} (ref : String) (run : Query → Bool)
    (spec : Query → Prop) : Prop where
  iff_spec : ∀ q, run q = true ↔ spec q
  accepts : ∃ q, run q = true
  rejects : ∃ q, run q = false

end Panini
