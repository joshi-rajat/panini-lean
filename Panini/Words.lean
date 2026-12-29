import Panini.Integration.NumberCase
import Panini.Integration.Direct
import Panini.Integration.Execution
import Panini.Integration.Marker
import Panini.Integration.Strong
import Panini.Integration.Nasal
import Panini.Integration.FirstVowel
import Panini.GradeAgreement

/-!
# From a count and case to a word and back

`generate` computes a case slot from a count, applies the independently
specified affix substitution, and runs the ranked search from its output.
The original triplet, replacement, continuation state and complete suffix
trace are preserved. No hand-chosen fuel is passed to the search.

The domain is the same as in Integration.Direct. Inputs are preanalysed
ordinary neuter short-a nouns in a direct case, without vocative, accent
or external sandhi. Fruit.base? conservatively excludes triggers of ṇatva.
The lexical conditions are assumptions, not tests on arbitrary strings.
-/

namespace Panini.Words

open Integration

abbrev Case := Batch.B160.Direct
abbrev History := Integration.Direct.History

def continueFrom (base : String) (s : Batch.B160.Sup) (e : Batch.B160.Ending) :
    List History :=
  match Direct.resume? e with
  | none => []
  | some t =>
    (Engine.runs Execution.system t).map fun run => ⟨base, s, e, t, run.1⟩

def generate (stem : String) (d : Case) (k : Nat) : List History :=
  match Fruit.base? stem, NumberCase.slot? (NumberCase.directCase d) k with
  | some base, some s =>
    (Batch.B160.rewriteSup .ordinary (Direct.noun base) s).flatMap (continueFrom base s)
  | _, _ => []

def words (stem : String) (d : Case) (k : Nat) : List String :=
  (generate stem d k).map Direct.History.surface

-- connects: Panini.Integration.NumberCase | Panini.Integration.Direct | slot_eq | The general seven-case grid gives exactly the two original triplets used in the direct case derivation.
theorem slot_eq (d : Case) (k : Nat) :
    NumberCase.slot? (NumberCase.directCase d) k =
      (Fruit.number? k).map (Direct.initial d) := by
  rw [NumberCase.slot?, NumberCase.number_eq_fruit]
  cases Fruit.number? k with
  | none => rfl
  | some n => cases d <;> cases n <;> rfl

theorem continue_eq (base : String) (d : Case) (n : Fruit.Number) :
    continueFrom base (Direct.initial d n) (Direct.substitute base d n) =
      [Direct.history base d n] := by
  have h : FruitRank.rank (Direct.shared n) ≤ 4 := by cases n <;> decide
  unfold continueFrom
  rw [(Direct.substitution base d n).2]
  simp only [Execution.execution _ 4 h, List.map_cons, List.map_nil,
    Direct.history, Direct.boundary_eq]

-- connects: Panini.Integration.Engine | Panini.Integration.Direct | history_eq | The search tree contains exactly the reference history, with no duplicate branches or truncated traces.
-- connects: Panini.Batch.B014 | Panini.Batch.B160 | history_eq | Choosing a number then applying the actual direct affix substitution agrees with the reference for every count, including zero.
theorem history_eq (stem : String) (d : Case) (k : Nat) :
    generate stem d k = (Direct.history? stem d k).toList := by
  rw [generate, slot_eq, Direct.history?]
  cases Fruit.base? stem with
  | none => rfl
  | some base =>
    cases Fruit.number? k with
    | none => rfl
    | some n =>
      change (Batch.B160.rewriteSup .ordinary (Direct.noun base) (Direct.initial d n)).flatMap
        (continueFrom base (Direct.initial d n)) = [Direct.history base d n]
      rw [Direct.rewrite_eq, List.flatMap_cons, List.flatMap_nil, List.append_nil, continue_eq]

/-- The specification checks a proposed record separately from generating it.
It checks the whole prefix, every step of the tail and the stopping point. -/
def verifies (stem : String) (d : Case) (k : Nat) (h : History) : Bool :=
  match Fruit.base? stem, Fruit.number? k with
  | some base, some n => Direct.check base d n h
  | _, _ => false

-- connects: Panini.Integration.Engine | Panini.Integration.Direct | verifies_iff | Replay of an externally supplied record accepts exactly the records in the search result.
theorem verifies_iff (stem : String) (d : Case) (k : Nat) (h : History) :
    verifies stem d k h = true ↔ h ∈ generate stem d k := by
  rw [history_eq, verifies, Direct.history?]
  cases Fruit.base? stem <;> cases Fruit.number? k <;>
    simp [Direct.check_iff, Option.mem_iff]

theorem words_eq (stem : String) (d : Case) (k : Nat) :
    words stem d k = (Direct.derive? stem d k).toList := by
  rw [words, history_eq, Direct.derive?]
  cases Direct.history? stem d k <;> rfl

-- connects: Panini.Integration.NumberCase | Panini.Integration.Direct | inverse | Inverting a generated string recovers exactly all compatible direct analyses and count classes.
theorem inverse (stem word : String) (d : Case) (k : Nat) :
    word ∈ words stem d k ↔
    ∃ n, Fruit.number? k = some n ∧ (stem,d,n) ∈ Direct.reconstruct word := by
  rw [words_eq, Option.mem_toList, Option.mem_iff, Direct.derive_iff]

-- coverage: 1.4.21 | forms | Every positive count above two generates just the plural on the guarded direct domain.
-- coverage: 1.4.22 | forms | Counts one and two respectively yield just the singular and dual after full direct case search.
theorem forms {stem base : String} (hb : Fruit.base? stem = some base)
    (d : Case) (k : Nat) :
    (base ++ "am" ∈ words stem d k ↔ k = 1) ∧
    (base ++ "e" ∈ words stem d k ↔ k = 2) ∧
    (base ++ "āni" ∈ words stem d k ↔ 3 ≤ k) := by
  simp only [words_eq, Option.mem_toList, Option.mem_iff]
  exact Direct.count_readings hb d k

theorem same_words (stem : String) (k : Nat) :
    words stem .nom k = words stem .acc k := by
  simp only [words_eq, Direct.derive_eq_fruit]

-- coverage: 4.1.2 | distinct_histories | Nominative and accusative records cannot coincide, including the dual where au and auṭ have the same surface.
theorem distinct_histories (stem : String) (k : Nat) (h : History) :
    h ∈ generate stem .nom k → h ∉ generate stem .acc k := by
  simp only [history_eq, Direct.history?]
  cases Fruit.base? stem <;> cases Fruit.number? k <;>
    simp [Option.mem_iff, Direct.history_eq_iff]
  all_goals rintro rfl; simp [Direct.history_eq_iff]

end Panini.Words

namespace Panini.Words

open Integration

/-! ### An independently checked analysis for a supplied phoneme sequence

The front excludes the final short a. It is already segmented into sounds.
The gender flag below varies over the two settings offered by B128. Only
the local am operation is compared, and its result is the same under both.
The plural uses the B163 placement replay and B151 lengthening. The dual
uses the ordinary internal vowel junction from B127.
-/

def crossForms (front : Batch.B163.Stem) (g : Batch.B128.Gender) : Fruit.Number → List String
  | .singular => FirstVowel.amForms (Nasal.spell front) .a .short g
  | .dual => Batch.B127.realize (Nasal.spell front) (.internal .short) (.plain .ii) ""
  | .plural => (Nasal.pluralForm front).toList

-- connects: Panini.Integration.FirstVowel | Panini.Integration.Nasal | surface_agreement | Singular retention and plural insertion use the same supplied stem as the direct-case derivation.
-- connects: Panini.GradeAgreement | Panini.Integration.Direct | surface_agreement | The internal vowel contraction equals the final dual in either direct case.
theorem surface_agreement (front : Batch.B163.Stem) (g : Batch.B128.Gender)
    (d : Case) (n : Fruit.Number) :
    crossForms front g n = [Direct.form (Nasal.spell front) d n] := by
  rw [Direct.form_eq_fruit]
  cases n with
  | singular =>
    obtain ⟨_, _, _, _, _, _, _, ha, he⟩ :=
      FirstVowel.checked_singular_agreement (Nasal.spell front) g
        (Fruit.trace_complete .singular)
    rw [crossForms, ha, he]
  | dual => exact GradeAgreement.dual_realization _
  | plural => rw [crossForms, (Nasal.plural_form front).1]; rfl

/-- Constraints come from separate algorithms. Only the suffix of the
nominative marker trace is compared after accusative replacement. -/
def Joint (front : Batch.B163.Stem) (d : Case) (k : Nat) (h : History) : Prop :=
  ∃ n : Fruit.Number, Fruit.number? k = some n ∧
    NumberCase.predict? (NumberCase.directCase d) k = some h.initial.citation ∧
    NumberCase.rewrite? (Direct.noun (Nasal.spell front)) (NumberCase.directCase d) k =
      some [h.replacement] ∧
    h.steps = (Marker.trace Marker.inflection n).drop 2 ∧
    (Strong.afterLength front n ≠ Strong.afterNum front n ↔
      Fruit.Rule.lengthen ∈ h.steps.map Prod.fst) ∧
    (Strong.afterNum front n ≠ [Strong.encode (Strong.shortStem front)] ↔
      Fruit.Rule.insertNum ∈ h.steps.map Prod.fst) ∧
    (∀ g, crossForms front g n = [h.surface])

-- connects: Panini.Integration.NumberCase | Panini.Integration.Marker | joint | The count-based case table and the independent marker analysis agree with one and the same complete search record.
-- connects: Panini.Integration.Nasal | Panini.Integration.Strong | joint | Placement and lengthening evidence is matched to actual transitions, including their absence.
-- connects: Panini.Integration.Engine | Panini.Batch.B160 | joint | Every result of ranked search has a case-dependent affix and its complete substitution list.
-- coverage: 1.3.9 | joint | The marker-deletion trace after substitution agrees with both direct case histories.
-- coverage: 7.1.72 | joint | Insertion changes the independently computed stem exactly when the resumed derivation inserts num.
-- coverage: 6.4.8 | joint | Lengthening of the inserted-n stem corresponds to the final change in both checked direct histories.
theorem joint {front : Batch.B163.Stem} {stem : String}
    (hb : Fruit.base? stem = some (Nasal.spell front)) (d : Case) (k : Nat)
    {h : History} (hh : h ∈ generate stem d k) : Joint front d k h := by
  rw [history_eq, Direct.history?, hb] at hh
  cases hn : Fruit.number? k with
  | none => simp [hn] at hh
  | some n =>
    simp [hn] at hh
    subst h
    refine ⟨n, hn, ?_, ?_, ?_, ?_, ?_, fun g => surface_agreement front g d n⟩
    · apply (NumberCase.slot_iff _ _ _).mp
      rw [slot_eq, hn]
      rfl
    · rw [NumberCase.rewrite?, slot_eq, hn]
      exact congrArg some (Direct.rewrite_eq _ _ _)
    · rw [Direct.steps_eq_fruit, Marker.trace_eq]
    · rw [Direct.steps_eq_fruit, (Strong.observed_changes front n).2]
      cases n <;> decide
    · rw [Direct.steps_eq_fruit, (Strong.observed_changes front n).1]
      cases n <;> decide

/-- The independent checks never remove the sole correct derivation. -/
theorem certificate_iff {front : Batch.B163.Stem} {stem : String}
    (hb : Fruit.base? stem = some (Nasal.spell front)) (d : Case) (k : Nat) (h : History) :
    verifies stem d k h = true ∧ Joint front d k h ↔ h ∈ generate stem d k :=
  ⟨fun hc => (verifies_iff ..).mp hc.1, fun hm => ⟨(verifies_iff ..).mpr hm, joint hb d k hm⟩⟩

example : words "phala" .acc 3 = ["phalāni"] ∧ words "phala" .nom 2 = ["phale"] ∧
    words "phala" .acc 1 = ["phalam"] ∧ words "phala" .nom 0 = [] := by decide

theorem phala (d : Case) (k : Nat) {h : History} (hh : h ∈ generate "phala" d k) :
    Joint Nasal.phal d k h := joint (by decide) d k hh

end Panini.Words
