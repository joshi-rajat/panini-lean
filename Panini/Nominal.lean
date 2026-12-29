import Panini.Concordance
import Panini.Record

/-!
# Inspecting case, number, and spelling

A caller can request an explanation in any of seven case rows on the
narrow neuter domain or list the wider masculine or neuter paradigm.
The latter includes optional pause spellings. An explanation displays
the primary spelling. Eligibility is as specified in the imported models.
The examples are single words in isolation, with lexical status given.
-/

namespace Panini.Nominal

open Batch B063 Integration Grammar

abbrev Explanation := List (String × String)

def explain? (stem : String) (c : Case) (k : Nat) : Option Explanation :=
  match c with
  | .nom => (Record.display stem .nom k).head?
  | .acc => (Record.display stem .acc k).head?
  | .instr => Obliques.explain? stem .instr k
  | .dat => Obliques.explain? stem .dat k
  | .abl => Obliques.explain? stem .abl k
  | .gen => Obliques.explain? stem .gen k
  | .loc => Obliques.explain? stem .loc k

def lastWord (rows : Option Explanation) : Option String :=
  (rows.bind List.getLast?).map Prod.snd

private theorem directLast (s : String) (d : Words.Case) (k : Nat) :
    lastWord (Record.display s d k).head? = Direct.derive? s d k := by
  rw [lastWord, Record.display, Record.generated, Direct.derive?, Direct.history?]
  cases Fruit.base? s with
  | none => cases Fruit.number? k <;> rfl
  | some b =>
    cases Fruit.number? k with
    | none => rfl
    | some n =>
      simp only [List.map_cons, List.head?_cons, Option.some_bind, List.getLast?_map,
        Option.map_map]
      exact Record.final n b d

-- connects: Panini.Record | Panini.Grammar.Obliques | citation | Every displayed derivation ends with the chosen citation word, across all seven cases, including rejection.
theorem citation (s : String) (c : Case) (k : Nat) :
    lastWord (explain? s c k) = Obliques.derive? s c k := by
  cases c with
  | nom => exact (directLast s .nom k).trans (Obliques.direct_derive s .nom k).symm
  | acc => exact (directLast s .acc k).trans (Obliques.direct_derive s .acc k).symm
  | instr => exact Obliques.explanation_matches s .instr k
  | dat => exact Obliques.explanation_matches s .dat k
  | abl => exact Obliques.explanation_matches s .abl k
  | gen => exact Obliques.explanation_matches s .gen k
  | loc => exact Obliques.explanation_matches s .loc k

-- connects: Panini.Record | Panini.Grammar.Paradigm | primary | All 21 displayed derivations on the common domain select the first of the wider generator's spellings.
theorem primary {s b : String} (hs : Fruit.base? s = some b)
    (ha : Retroflex.supported b = true) (c : Case) (k : Nat) :
    lastWord (explain? s c k) = (Paradigm.derive? s .neuter c k).bind List.head? := by
  rw [citation, Concordance.generators hs ha]
  unfold Obliques.derive? Obliques.deriveAll?
  rw [hs]
  cases NumberCase.number? k <;> rfl

/-- Each analysis of an explained word includes the requested case
and the number class of the supplied count, even for ambiguous forms. -/
-- connects: Panini.Record | Panini.Grammar.Paradigm | recover | Feed the last line of the trace to the seven-case analyzer and recover the requested reading among all candidates.
theorem recover {s b w : String} (hs : Fruit.base? s = some b)
    (ha : Retroflex.supported b = true) {c : Case} {k : Nat}
    (hw : lastWord (explain? s c k) = some w) :
    ∃ n, NumberCase.number? k = some n ∧ (c, n) ∈ Paradigm.analyze s .neuter w := by
  rw [primary hs ha] at hw
  rw [← Paradigm.derive_inverse_iff]
  cases h : Paradigm.derive? s .neuter c k with
  | none => simp [h] at hw
  | some xs =>
    refine ⟨xs, rfl, ?_⟩
    cases xs with
    | nil => simp [h] at hw
    | cons x xs =>
      simp [h] at hw
      simp [hw]

structure Entry where
  cell : Paradigm.Cell
  spellings : List String
  deriving DecidableEq, Repr

def table (s : String) (g : Paradigm.Gender) : List Entry :=
  match Retroflex.base? s with
  | none => []
  | some b => allCells.map fun cn => ⟨cn, Paradigm.forms b g cn.1 cn.2⟩

theorem layout {s b : String} (h : Retroflex.base? s = some b) (g : Paradigm.Gender) :
    (table s g).map Entry.cell = allCells ∧
      (table s g).length = 21 ∧ ((table s g).map Entry.cell).Nodup := by
  have he : (table s g).map Entry.cell = allCells := by simp [table, h, Function.comp_def]
  rw [he, ← List.length_map (f := Entry.cell), he]
  decide

-- connects: Panini.Grammar.Paradigm | Panini.Batch.B063 | table_inverse | The displayed table contains precisely the case and number readings returned by parsing, even for rejected stems and alternate spellings.
theorem table_inverse (s w : String) (g : Paradigm.Gender) (cn : Paradigm.Cell) :
    (∃ row ∈ table s g, row.cell = cn ∧ w ∈ row.spellings) ↔
      cn ∈ Paradigm.analyze s g w := by
  rcases cn with ⟨c,n⟩
  cases h : Retroflex.base? s <;> simp [table, h, Paradigm.analyze, Paradigm.search]
  constructor
  · rintro ⟨_, ⟨a, k, hm, rfl⟩, he, hw⟩
    cases he
    exact ⟨hm, hw⟩
  · rintro ⟨hm, hw⟩
    exact ⟨_, ⟨c, n, hm, rfl⟩, rfl, hw⟩

theorem examples :
    lastWord (explain? "phala" .loc 1) = some "phale" ∧
    lastWord (explain? "phala" .acc 2) = some "phale" ∧
    lastWord (explain? "phala" .abl 1) = some "phalāt" ∧
    explain? "phala" .gen 0 = none ∧
    explain? "patra" .nom 3 = none ∧
    Paradigm.derive? "patra" .neuter .nom 3 = some ["patrāṇi"] := by decide +kernel

end Panini.Nominal
