import Panini.PluralTrace
import Panini.Grammar.Scheduler
import Panini.Grammar.Paradigm

/-!
# Competition at the four live endings

The hypotheses are those in DeclensionPriority and LiveBhis: ordinary
short-a stems, visible endings, no lexical or Vedic override. In particular
the scope of a rule is compared on these four environments only.

The independent specification below uses containment of domains and the
catalog order. The executable side uses the local tests and the 1.4.2
procedure, with its two notions of a site. It preserves the identity of
the winner, even when two edits would have the same spelling.
-/

namespace Panini.Whole.Boundary

open Conflict Conflict.Rule Conflict.Transfer Batch

inductive Slot where
  | instrumental | sharedPlural | sharedDual | locative
  deriving DecidableEq, Repr

def Slot.ending : Slot → Ending
  | .instrumental => .bhis
  | .sharedPlural => .bhyas
  | .sharedDual => .bhyam
  | .locative => .su

def read : String → Option Slot
  | "bhis" => some .instrumental
  | "bhyas" => some .sharedPlural
  | "bhyām" => some .sharedDual
  | "sup" => some .locative
  | _ => none

/-- A reference classification by morphological environment. -/
def Applies (u : Slot) : Rule → Prop
  | .replace => u = .instrumental
  | .lengthen => u ≠ .locative
  | .raise => u ≠ .sharedDual

def Subdomain (r q : Rule) := ∀ u, Applies u r → Applies u q

def Wins (u : Slot) (r : Rule) :=
  Applies u r ∧ ∀ q, Applies u q → q ≠ r →
    (Subdomain r q ∧ ¬Subdomain q r) ∨
    (¬Subdomain r q ∧ ¬Subdomain q r ∧
      Catalog.ordinal (Grammar.Scheduler.source q) < Catalog.ordinal (Grammar.Scheduler.source r))

private theorem subdomain (r q : Rule) :
    Subdomain r q ↔ r = q ∨ r = .replace := by
  cases r <;> cases q <;> simp [Subdomain, Applies]
  all_goals exact ⟨.sharedPlural, by decide⟩

def principal : Slot → Rule
  | .instrumental => .replace
  | .sharedPlural | .locative => .raise
  | .sharedDual => .lengthen

theorem wins_iff (u : Slot) (r : Rule) : Wins u r ↔ r = principal u := by
  have rr (p : Rule → Prop) : (∀ q, p q) ↔ p .replace ∧ p .lengthen ∧ p .raise :=
    ⟨fun h => ⟨h _,h _,h _⟩, fun h q => by cases q; exact h.1; exact h.2.1; exact h.2.2⟩
  unfold Wins
  rw [rr]
  simp only [subdomain]
  cases u <;> cases r <;> simp [Applies,principal] <;> decide

def winning (base : String) (split : Bool) (u : Slot) : List Rule :=
  let s := start u.ending
  let active := Live.liveChoices base.data s
  active.filter fun r => !(active.any (displaced split s r))

theorem choices (b : String) (u : Slot) (r : Rule) :
    r ∈ Live.liveChoices b.data (start u.ending) ↔ Applies u r := by
  rw [Live.same_choices]
  cases u <;> cases r <;> simp [Applies] <;> decide

theorem unique (b : String) (split : Bool) (u : Slot) :
    winning b split u = [principal u] := by
  simp only [winning,Live.same_choices]
  cases split <;> cases u <;> decide +kernel

-- coverage: 1.4.2 | winner_iff | For any ordinary stem prefix the live tests and two-site decision give exactly the rule licensed by the domain comparison and catalog order at all four endings.
-- connects: Panini.LiveBhis | Panini.Grammar.Scheduler | winner_iff | Compare the live winner, retaining its identity, with the separate order on valid citations.
theorem winner_iff (b : String) (split : Bool) (u : Slot) (r : Rule) :
    r ∈ winning b split u ↔ Wins u r := by
  rw [unique, List.mem_singleton, wins_iff]

/-- A winner discharges the conflict. Re-running the three tests on
the resulting live state cannot start another round. -/
theorem quiescent (b : String) (split : Bool) (u : Slot) (r : Rule)
    (h : r ∈ winning b split u) :
    Live.liveChoices b.data (effect (start u.ending) r) = [] := by
  rw [Live.same_choices]
  apply terminal_after_one
  rw [← Live.same_choices b.data]
  exact (choices b u r).mpr ((winner_iff b split u r).mp h).1

/-- Feed the *actual* edited vowel and ending into the junction. The
locative branch passes the changed e to the local ṣatva test. The pause
operation is deliberately deferred. -/
def junction (s : State) : String :=
  match s.ending with
  | .ais =>
    match Trace.body [] s with
    | some xs => String.mk (xs ++ ['s'])
    | none => s.vowel.text ++ "ais"
  | .su =>
    if s.vowel == .e &&
        B194.inflect .affix [.sound .e] [.sound .u] == [.sound .e, .sound .«ṣ», .sound .u]
    then "eṣu" else s.vowel.text ++ "su"
  | .bhis => s.vowel.text ++ "bhis"
  | .bhyas => s.vowel.text ++ "bhyas"
  | .bhyam => s.vowel.text ++ "bhyām"

def beforePause : Slot → String
  | .instrumental => "ais"
  | .sharedPlural => "ebhyas"
  | .sharedDual => "ābhyām"
  | .locative => "eṣu"

theorem joined (u : Slot) :
    junction (effect (start u.ending) (principal u)) = beforePause u := by
  cases u <;> decide

end Panini.Whole.Boundary
