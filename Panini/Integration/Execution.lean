import Panini.Integration.Engine
import Panini.Integration.FruitRank
import Panini.Catalog

/-!
# Complete derivations with inspectable rule citations

The ranked search is independent of the replay checker. We compare them on
every boundary state, then relate a concrete count and stem to the displayed
explanation. The premises of Fruit (ordinary neuter nominative and conservative
input checks) still apply. Membership of the citations in the chosen edition
checks their numbers, leaving interpretation to the separate agreement studies.
-/

namespace Panini.Integration.Execution

open Fruit

def system : Engine.System State Rule where
  next s := (step s).toList
  rank := FruitRank.rank
  decreases := by
    intro s r t h
    apply FruitRank.decreases
    simpa using h

theorem deterministic : Engine.Deterministic system := by
  intro s
  change (step s).toList.length ≤ 1
  cases step s <;> simp

-- connects: Panini.Integration.Engine | Panini.Integration.FruitRank | legal_iff | Legal paths coincide with exact replay ending at a terminal state.
theorem legal_iff (s t : State) (xs : Trace) :
    Engine.Legal system s xs t ↔
    FruitRank.replay s xs = some t ∧ step t = none := by
  constructor
  · intro h
    induction h with
    | @stop u he =>
      refine ⟨rfl, ?_⟩
      change (step u).toList = [] at he
      cases h : step u <;> simp_all
    | step he _ ih =>
      simp only [system, Option.mem_toList, Option.mem_iff] at he
      simp [FruitRank.replay, he, ih]
  · induction xs generalizing s with
    | nil =>
      rintro ⟨h, ht⟩
      have e : s = t := Option.some.inj h
      subst s
      apply Engine.Legal.stop
      simp [system, ht]
    | cons e es ih =>
      obtain ⟨r,u⟩ := e
      rintro ⟨h, ht⟩
      simp only [FruitRank.replay] at h
      split at h
      · rename_i hs
        apply Engine.Legal.step _ (ih u ⟨h, ht⟩)
        simp [system, hs]
      · contradiction

-- connects: Panini.Integration.Engine | Panini.Fruit | replay_iff | For every initial state, search emits exactly the completed traces accepted by the original checker.
theorem replay_iff (s : State) (xs : Trace) :
    complete s xs = true ↔ ∃ t, (xs, t) ∈ Engine.runs system s := by
  simp only [FruitRank.complete_iff_replay, Engine.mem_runs, legal_iff]

theorem execution (s : State) (fuel : Nat) (h : FruitRank.rank s ≤ fuel) :
    Engine.runs system s = [(run fuel s, FruitRank.advance fuel s)] := by
  apply Engine.Legal.runs_singleton _ deterministic
  exact (legal_iff ..).mpr ⟨(FruitRank.run_spec fuel s).1,
    (FruitRank.terminal_iff fuel s).mpr h⟩

theorem runs_exact (n : Number) :
    Engine.runs system (start n) =
      [(trace n, FruitRank.endpoint (start n) (trace n))] :=
  execution _ 6 (FruitRank.rank_le_six _)

def derive (stem : String) (count : Nat) : List (Trace × String) :=
  match base? stem, number? count with
  | some base, some n =>
    (Engine.runs system (start n)).map fun p => (p.1, base ++ p.2.tail)
  | _, _ => []

-- connects: Panini.Fruit | Panini.Integration.Engine | sound_complete | Every generated trace and word has a matching input analysis and every such completed analysis is generated.
theorem sound_complete (stem : String) (k : Nat) (xs : Trace) (word : String) :
    (xs, word) ∈ derive stem k ↔ ∃ base n, base? stem = some base ∧
      number? k = some n ∧ complete (start n) xs = true ∧ form base n = word := by
  cases hb : base? stem <;> cases hn : number? k <;>
    simp [derive, hb, hn, runs_exact, complete_iff, form, FruitRank.endpoint]
  exact fun _ => eq_comm

theorem forms (stem : String) (k : Nat) :
    (derive stem k).map Prod.snd = (derive? stem k).toList := by
  cases hb : base? stem <;> cases hn : number? k <;>
    simp [derive, derive?, hb, hn, runs_exact, form, FruitRank.endpoint]

theorem display (stem : String) (k : Nat) :
    (derive stem k).map Prod.snd =
      (((explain? stem k).bind List.getLast?).map Prod.snd).toList := by
  rw [explanation_matches, forms]

def cites : Rule → List Catalog.Ref
  | .attach => [⟨4,1,2⟩]
  | .replaceSu => [⟨7,1,24⟩]
  | .replaceAu => [⟨7,1,19⟩]
  | .replaceJas => [⟨7,1,20⟩]
  | .eraseMarker => [⟨1,3,8⟩, ⟨1,3,9⟩]
  | .classify => [⟨1,1,42⟩]
  | .insertNum => [⟨7,1,72⟩, ⟨1,1,47⟩]
  | .lengthen => [⟨6,4,8⟩]
  | .guna => [⟨6,1,87⟩]
  | .keepFirst => [⟨6,1,107⟩]

def refText (r : Catalog.Ref) : String := s!"{r.a}.{r.p}.{r.n}"

theorem cite_text (r : Rule) :
    String.intercalate ", " ((cites r).map refText) = r.sutra := by
  cases r <;> decide

-- connects: Panini.Catalog | Panini.Fruit | cited_in_inventory | Each cited step has a nonempty list of references from the chosen numbering.
theorem cited_in_inventory (r : Rule) :
    cites r ≠ [] ∧ ∀ x ∈ cites r, x ∈ Catalog.refs := by
  constructor
  · cases r <;> decide
  · intro x h
    apply (Catalog.mem_refs x).mpr
    cases r <;> simp [cites] at h
    all_goals repeat' first | subst x | cases h
    all_goals decide

theorem indexed_trace (xs : Trace) (x : Catalog.Ref)
    (h : x ∈ xs.flatMap (fun e => cites e.1)) :
    x ∈ Catalog.refs := by
  obtain ⟨e, _, hx⟩ := List.mem_flatMap.mp h
  exact (cited_in_inventory e.1).2 x hx

example : (derive "phala" 2).map Prod.snd = ["phale"] := by decide
example : derive "phala" 0 = [] := by decide
example : derive "patra" 3 = [] := by decide

end Panini.Integration.Execution
