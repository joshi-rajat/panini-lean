import Panini.Grammar.Paradigm
import Panini.Grammar.Obliques
import Panini.Words

/-!
# Comparing the two seven-case derivations

The trace-based derivation O assumes the nasal stays dental. The gender-aware
derivation P scans the preceding sounds. Both assume the same lexical class
and pause conventions documented in their respective modules. First compare
the functions on arbitrary raw prefixes, even outside O's parser domain.
Then prove agreement on the actual intersection of the input guards. All
equalities compare ordered lists, including the second ablative spelling.
-/

namespace Panini.Concordance

open Batch B063 Integration Grammar

/-- Only these four neuter cells expose the choice between n and ṇ. -/
def nasalCell (c : Case) (n : Count) : Bool :=
  match c, n with
  | .nom, .pl | .acc, .pl | .instr, .sg | .gen, .pl => true
  | _, _ => false

private theorem splitPrefix (b : String) (xs ys : List String) :
    xs.map (b ++ ·) = ys.map (b ++ ·) ↔ xs = ys := by
  have cancel (x y : String) : b ++ x = b ++ y ↔ x = y := by
    constructor
    · intro h
      have hd := congrArg String.data h
      simp only [String.data_append] at hd
      exact congrArg String.mk (List.append_inj_right hd rfl)
    · rintro rfl
      rfl
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons x xs ih => cases ys <;> simp [cancel, ih]

private theorem raw (b : String) (c : Case) (n : Count) :
    Obliques.forms b c n =
      ((Obliques.ending c n).citation :: (Obliques.ending c n).variants).map (b ++ ·) := rfl

-- coverage: 8.4.1 | difference | Within 21 neuter cells the two ending calculations differ exactly at four nasal-bearing cells under a live trigger.
-- connects: Panini.Grammar.Paradigm | Panini.Grammar.Obliques | difference | Compare complete ordered spellings of every neuter case and number before restricting to the overlap of stem guards.
-- connects: Panini.Integration.Retroflex | Panini.Grammar.Obliques | difference | The discarded context matters precisely when a surviving trigger and a mutable suffix nasal coincide.
theorem difference (b : String) (c : Case) (n : Count) :
    Paradigm.forms b .neuter c n ≠ Obliques.forms b c n ↔
      Retroflex.Live b ∧ nasalCell c n = true := by
  rw [Paradigm.forms, raw, ne_eq, splitPrefix, ← Retroflex.live_iff]
  by_cases h : Retroflex.nasalAfter b = 'R'
  · rw [h, beq_self_eq_true, and_iff_right rfl]
    cases c <;> cases n <;> decide
  · rw [show (Retroflex.nasalAfter b == 'R') = false from by simp [h]]
    simp only [h, false_and, iff_false]
    all_goals cases c <;> cases n <;> decide

theorem inactive {s b : String} (hs : Fruit.base? s = some b) : ¬ Retroflex.Live b := by
  rintro ⟨pre, c, gap, he, ht, _⟩
  have h := (Retroflex.fruit_guard hs).1
  simp [he, List.any_append, ht] at h

theorem all_cells {s b : String} (hs : Fruit.base? s = some b) (c : Case) (n : Count) :
    Paradigm.forms b .neuter c n = Obliques.forms b c n := by
  apply Decidable.byContradiction
  intro h
  exact inactive hs ((difference b c n).mp h).1

-- connects: Panini.Grammar.Paradigm | Panini.Grammar.Obliques | generators | The parsers and all generated alternatives agree on the restricted domain for any supplied count, including zero.
theorem generators {s b : String} (hs : Fruit.base? s = some b)
    (ha : Retroflex.supported b = true) (c : Case) (k : Nat) :
    Paradigm.derive? s .neuter c k = Obliques.deriveAll? s c k := by
  unfold Paradigm.derive? Obliques.deriveAll?
  rw [(Retroflex.fruit_guard hs).2 ha, hs]
  cases NumberCase.number? k <;> simp [all_cells hs]

-- connects: Panini.Grammar.Paradigm | Panini.Grammar.Obliques | analyzers | Agreement covers every analysis in order, even on unattested words.
theorem analyzers {s b : String} (hs : Fruit.base? s = some b)
    (ha : Retroflex.supported b = true) (w : String) :
    Paradigm.analyze s .neuter w = Obliques.analyze s w := by
  unfold Paradigm.analyze Obliques.analyze
  rw [(Retroflex.fruit_guard hs).2 ha, hs]
  change Paradigm.search b .neuter w = _
  unfold Paradigm.search
  apply congrArg (fun p => List.filter p allCells)
  funext cn
  cases cn
  simp [all_cells hs, Bool.eq_iff_iff]

-- connects: Panini.Words | Panini.Grammar.Paradigm | direct | The ranked history interpreter recovers precisely the direct readings of the seven-case analyzer when count and stem are known.
theorem direct {s b : String} (hs : Fruit.base? s = some b)
    (ha : Retroflex.supported b = true) (w : String) (d : Words.Case) (k : Nat) :
    w ∈ Words.words s d k ↔ ∃ n, NumberCase.number? k = some n ∧
      (NumberCase.directCase d, n) ∈ Paradigm.analyze s .neuter w := by
  rw [← Paradigm.derive_inverse_iff, Paradigm.direct_agreement hs ha, Words.words_eq]
  cases Direct.derive? s d k <;> simp

end Panini.Concordance
