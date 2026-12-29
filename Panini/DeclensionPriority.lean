import Panini.Certified.Designations
import Panini.Conflict

/-!
# Which pair actually reaches the textual tie-break?

The small declension study identified an order from two target forms.
Here we compute the three applicability sets directly from its guard
tests. A proper inclusion is resolved by a separate, explicit assumption
that a stricter domain wins over a wider one. Only the remaining
equal-strength pairs go to the 1.4.2 decision procedure. Neither fixed
priority scores nor desired outputs are inputs to this procedure.

Two possible notions of site are tested. One treats the stem and ending
as a single decision, the other distinguishes their two slots. All three
proposals are visible, with equal internality. We compute the cells
after a proposed change from its effect. The effects are represented by
the complete new vowel and ending.

This is deliberately a finite fragment. In the last theorem we allow
arbitrary new applicability cells and characterize exactly which ones
can change the comparison of 7.1.9 with 7.3.103 at bhis.
-/
namespace Panini.Conflict.Transfer

open Rule
open Certified.Designations (Proposal room Room later LaterLaw exactLater)

def code : State → Nat
  | ⟨.a,.bhis⟩ => 0
  | ⟨.a,.bhyas⟩ => 1
  | ⟨.a,.bhyam⟩ => 2
  | ⟨.a,.su⟩ => 3
  | _ => 4

def number : Rule → Nat
  | .replace => 71009
  | .lengthen => 73102
  | .raise => 73103

def cells (r : Rule) :=
  ((inputs.map start).filter (fun s => enabled s r)).map code

theorem cells_exact (s : State) (r : Rule) :
    code s ∈ cells r ↔ enabled s r = true := by
  obtain ⟨v,u⟩ := s
  cases v <;> cases u <;> cases r <;> decide

def combined (s : State) : List String := [s.vowel.text, match s.ending with
  | .bhis => "bhis" | .bhyas => "bhyas" | .bhyam => "bhyām"
  | .su => "su" | .ais => "ais"]

theorem code_effect (s : State) (r : Rule) (h : enabled s r = true) :
    code (effect s r) = 4 := by
  obtain ⟨v,u⟩ := s
  cases v <;> cases u <;> cases r <;> first | rfl | contradiction

def action (splitSlots : Bool) (s : State) (r : Rule) (extra : List Nat := []) :
    Proposal :=
  ⟨number r, ⟨0, if splitSlots && r == replace then 1 else 0, 0⟩,
    cells r ++ extra.map (· + 5), combined (effect s r)⟩

def test (splitSlots : Bool) (s : State) (r q : Rule)
    (left right : List Nat := []) : Certified.Designations.Conflict :=
  ⟨code s, action splitSlots s r left, action splitSlots s q right,
    code (effect s r), code (effect s q), .internal, .internal, action splitSlots s q right⟩

def strict (p q : Proposal) := !(room p q) && room q p

theorem proper_inclusion (slots : Bool) (s : State) (r q : Rule) :
    strict (action slots s r) (action slots s q) = narrower r q := by
  cases r <;> cases q <;> rfl

def displaced (slots : Bool) (s : State) (r q : Rule) :=
  strict (action slots s q) (action slots s r) || later (test slots s r q)

def resolve (slots : Bool) (s : State) :=
  let rs := candidates s
  (rs.filter fun r => !(rs.any (displaced slots s r))).map (effect s)

theorem agreement (slots : Bool) (s : State) : resolve slots s = outcomes scopeFirst s := by
  obtain ⟨v,u⟩ := s
  cases slots <;> cases v <;> cases u <;> decide +kernel


-- coverage: 1.4.2 | two_forms | In the three-rule system, resolve strict inclusion before the equal-strength comparison and obtain the two target spellings under either choice of site.
-- connects: Panini.Certified.Designations | Panini.Conflict | two_forms | The exact two-proposal resolver recovers the outcomes, without feeding any expected spelling into the comparison.
theorem two_forms (slots : Bool) :
    (resolve slots (start .bhis)).map (display "mantr") = [some "mantraiḥ"] ∧
    (resolve slots (start .bhyas)).map (display "mantr") = [some "mantrebhyaḥ"] := by
  rw [agreement,agreement]
  exact (mantra_priority_iff scopeFirst).mpr ((priority_iff scopeFirst).mp scope_fits)

/-- The two competing stem operations each have independent room.
At bhis, selecting a stem change by textual order *against the ending*
does not follow from the equal-strength convention. -/
theorem distinctions (slots : Bool) :
    later (test slots (start .bhis) lengthen raise) = true ∧
    later (test slots (start .bhyas) lengthen raise) = true ∧
    later (test slots (start .bhis) replace lengthen) = false ∧
    later (test slots (start .bhis) replace raise) = false := by
  cases slots <;> decide +kernel

private theorem only_left (xs ys : List Nat) :
    Room (action false (start .bhis) replace xs) (action false (start .bhis) raise ys)
      ↔ ∃ i ∈ xs, i ∉ ys := by
  have a : cells replace = [0] := by decide
  have b : cells raise = [0,1,3] := by decide
  simp only [Room,action,a,b,List.mem_append,List.mem_map,List.mem_cons,
    List.not_mem_nil,or_false]
  constructor
  · rintro ⟨v,h,miss⟩
    rcases h with h | ⟨i,hi,he⟩
    · exact False.elim (miss (.inl (.inl h)))
    · exact ⟨i,hi,fun hiy => miss (.inr ⟨i,hiy,he⟩)⟩
  · rintro ⟨i,hi,hiy⟩
    refine ⟨i+5, .inr ⟨i,hi,rfl⟩, ?_⟩
    rintro (h|⟨j,hj,he⟩)
    · omega
    · exact hiy (Nat.add_right_cancel he ▸ hj)

private theorem only_right (xs ys : List Nat) :
    Room (action false (start .bhis) raise ys) (action false (start .bhis) replace xs) := by
  have a : cells replace = [0] := by decide
  have b : cells raise = [0,1,3] := by decide
  refine ⟨1,by simp [action,b],?_⟩
  simp only [action,a,List.mem_append,List.mem_map,List.mem_singleton]
  rintro (h|⟨j,_,he⟩) <;> omega

private theorem outside (xs : List Nat) : 4 ∉ xs.map (· + 5) := by
  intro h
  obtain ⟨_,_,he⟩ := List.mem_map.mp h
  omega

/-- Additional cells are disjoint from the original five codes. They
may repeat, appear in any order or coincide between the two lists. Both
prescriptions still conflict on the original bhis case, and neither
still applies after the other. -/
theorem changes_iff (xs ys : List Nat) :
    later (test false (start .bhis) replace raise xs ys) = true ↔
      ∃ i ∈ xs, i ∉ ys := by
  rw [exactLater.iff_spec]
  have a : cells replace = [0] := by decide
  have b : cells raise = [0,1,3] := by decide
  simp only [LaterLaw,Certified.Designations.Clash,Certified.Designations.EqualStrength,
    test, only_left, only_right, and_true, true_and]
  simp [action,code,start,number,a,b,combined,effect,Vowel.text,outside]


-- coverage: 1.4.2 | new_evidence | For any two finite lists of additional applicability contexts, the later-rule choice of 7.3.103 over 7.1.9 at bhis requires a shared site and precisely an extra context for 7.1.9 alone.
-- connects: Panini.Certified.Designations | Panini.Conflict | new_evidence | Pass through exactLater to characterize all changes in the textual comparison, with fresh cells beyond the original partition.
theorem new_evidence (slots : Bool) (xs ys : List Nat) :
    later (test slots (start .bhis) replace raise xs ys) = true ↔
      slots = false ∧ ∃ i ∈ xs, i ∉ ys := by
  cases slots with
  | false => simp only [true_and,changes_iff]
  | true =>
    rw [exactLater.iff_spec]
    simp [LaterLaw,Certified.Designations.Clash,test,action]

/-- The extended domains can reverse the comparison while keeping the
four original environments fixed. This is a synthetic distinguishing
context, not a claim that Sanskrit provides a fifth ending. -/
theorem controls :
    later (test false (start .bhis) replace raise [] []) = false ∧
    later (test false (start .bhis) replace raise [0] []) = true ∧
    later (test false (start .bhis) replace raise [0] [0]) = false ∧
    later (test true (start .bhis) replace raise [0] []) = false := by decide

end Panini.Conflict.Transfer
