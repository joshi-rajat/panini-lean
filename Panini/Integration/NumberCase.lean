import Panini.Batch.B014
import Panini.Batch.B063
import Panini.FruitAgreement

/-!
# From a count to an affix and back

The caller supplies a grammatical case and an ordinary count reading.
Zero is outside this exercise. There is no inference of case from syntax,
and no handling of honorific or collective number. The strings at the
attachment stage are technical citations including markers. Thus au and
auṭ differ even though they may later have the same realization.

All seven rows use the analysis in B063 and the number rule in B014.
See https://www.learnsanskrit.org/vyakarana/subanta/sup/ for the table.
-/

namespace Panini.Integration.NumberCase

open Panini.Batch B063

/-- Choose a column without consulting Fruit or its trace. -/
def number? : Nat → Option Count := B014.select (.sg, .du, .pl)

/-- Predict the original affix for any of the seven case rows. -/
def predict? (c : Case) : Nat → Option String :=
  B014.select (sup c .sg, sup c .du, sup c .pl)

-- coverage: 1.4.21 | count_iff | At least three selects the plural column of the nominal table.
-- coverage: 1.4.22 | count_iff | One and two select singular and dual. Zero is outside the exercise.
-- connects: Panini.Batch.B014 | Panini.Batch.B063 | count_iff | Recover the exact count conditions on the three nominal columns.
theorem count_iff (k : Nat) :
    (number? k = none ↔ k = 0) ∧
    (number? k = some .sg ↔ k = 1) ∧
    (number? k = some .du ↔ k = 2) ∧
    (number? k = some .pl ↔ 3 ≤ k) := by
  match k with
  | 0 | 1 | 2 => decide
  | _ + 3 => simp [number?, B014.select, B014.column]

-- connects: Panini.Batch.B014 | Panini.Batch.B063 | predict_eq | Selection in an affix row equals selection of the number followed by lookup.
theorem predict_eq (c : Case) (k : Nat) :
    predict? c k = (number? k).map (sup c) := by
  unfold predict? number? B014.select
  cases B014.column k with
  | none => rfl
  | some v => cases v <;> rfl

theorem predict_none_iff (c : Case) (k : Nat) : predict? c k = none ↔ k = 0 := by
  rw [predict_eq, ← (count_iff k).1]
  cases number? k <;> simp

def attach? (b : Base) (c : Case) (k : Nat) : Option (Base × Affix) :=
  (number? k).bind fun n => attach c n b

/-- Inverse search at the citation stage. Keep all compatible cases. -/
def casesFor (k : Nat) (x : String) : List Case :=
  ((readSup x).filter fun cn => number? k == some cn.2).map Prod.fst

-- coverage: 4.1.2 | mem_casesFor | At every count the inverse accepts exactly the cases predicting this sup citation, including shared names.
-- connects: Panini.Batch.B014 | Panini.Batch.B063 | mem_casesFor | Filtering the full inverse table by count inverts prediction in every case row.
theorem mem_casesFor (c : Case) (k : Nat) (x : String) :
    c ∈ casesFor k x ↔ predict? c k = some x := by
  rw [predict_eq]
  simp only [casesFor, List.mem_map, List.mem_filter, Prod.exists, beq_iff_eq]
  constructor
  · rintro ⟨_, n, ⟨hx, hn⟩, rfl⟩
    simp [hn, (readSupIff _ _ _).mp hx]
  · intro h
    cases hn : number? k with
    | none => simp [hn] at h
    | some n =>
      simp [hn] at h
      exact ⟨c, n, ⟨(readSupIff _ _ _).mpr h, rfl⟩, rfl⟩

-- coverage: 4.1.1 | attach_iff | The count and citation must match and the supplied base must be plain or have a modeled feminine extension.
-- connects: Panini.Batch.B014 | Panini.Batch.B063 | attach_iff | A matching count and citation cannot license attachment to roots or inflected inputs.
theorem attach_iff (b : Base) (c : Case) (k : Nat) (x : String) :
    attach? b c k = some (b, .nominal x) ↔
      c ∈ casesFor k x ∧ ((∃ s, b = .plain s) ∨ (∃ s a, b = .extended s a)) := by
  rw [mem_casesFor, predict_eq]
  unfold attach?
  cases number? k <;> cases b <;> simp [attach]

/-- A successful inverse has no duplicate rows, including at shared names. -/
theorem casesFor_nodup (k : Nat) (x : String) : (casesFor k x).Nodup := by
  cases h : casesFor k x with
  | nil => simp
  | cons c cs =>
    have hc : c ∈ casesFor k x := by rw [h]; simp
    rw [mem_casesFor, predict_eq] at hc
    rw [← h]
    cases hn : number? k with
    | none => simp [hn] at hc
    | some n =>
      simp [hn] at hc
      subst x
      simp only [casesFor, hn]
      cases c <;> cases n <;> decide

-- coverage: 4.1.2 | ambiguous_iff | The original affixes shared by different cases at a given count are exactly bhyām, os and bhyas.
-- connects: Panini.Batch.B014 | Panini.Batch.B063 | ambiguous_iff | Determine every residual case ambiguity for a given natural count and citation.
theorem ambiguous_iff (k : Nat) (x : String) :
    1 < (casesFor k x).length ↔
      (k = 2 ∧ (x = "bhyām" ∨ x = "os")) ∨ (3 ≤ k ∧ x = "bhyas") := by
  rw [← (count_iff k).2.2.1, ← (count_iff k).2.2.2]
  constructor
  · intro h
    obtain ⟨c, hc⟩ := List.exists_mem_of_length_pos (Nat.lt_trans (by decide : 0 < 1) h)
    rw [mem_casesFor, predict_eq] at hc
    cases hn : number? k with
    | none => simp [hn] at hc
    | some n =>
      simp [hn] at hc
      subst x
      simp only [casesFor, hn] at h
      revert h
      cases c <;> cases n <;> decide
  · rintro (⟨hn, rfl | rfl⟩ | ⟨hn, rfl⟩) <;> simp only [casesFor, hn] <;> decide

/-!
## The intersection of the two affix inventories

B160 has entries for the six direct affixes, all five oblique singulars
and instrumental plural. A missing slot is distinct from a represented
slot with an explicit deletion or a retained affix. The latter two give
nonempty lists of grammatical decisions.
-/

def coordinate : Case → Count → Option B160.Sup
  | .nom, .sg => some (.direct .nom .sg)
  | .nom, .du => some (.direct .nom .du)
  | .nom, .pl => some (.direct .nom .pl)
  | .acc, .sg => some (.direct .acc .sg)
  | .acc, .du => some (.direct .acc .du)
  | .acc, .pl => some (.direct .acc .pl)
  | .instr, .sg => some .Ta
  | .instr, .pl => some .bhis
  | .dat, .sg => some .Ne
  | .abl, .sg => some .Nasi
  | .gen, .sg => some .Nas
  | .loc, .sg => some .Ni
  | _, _ => none

def slot? (c : Case) (k : Nat) : Option B160.Sup :=
  (number? k).bind (coordinate c)

def rewrite? (b : B160.Nominal) (c : Case) (k : Nat) : Option (List B160.Ending) :=
  (slot? c k).map (B160.rewriteSup .ordinary b)

-- connects: Panini.Batch.B063 | Panini.Batch.B160 | coordinate_iff | The typed slot translation is exact on the intersection of the two affix inventories.
theorem coordinate_iff (c : Case) (n : Count) (s : B160.Sup) :
    coordinate c n = some s ↔ sup c n = s.citation := by
  cases s with
  | direct d m => cases d <;> cases m <;> cases c <;> cases n <;> decide
  | _ => cases c <;> cases n <;> decide

-- connects: Panini.Batch.B014 | Panini.Batch.B160 | slot_iff | The B160 rewrite slot exists exactly at counts predicting its original citation.
theorem slot_iff (c : Case) (k : Nat) (s : B160.Sup) :
    slot? c k = some s ↔ predict? c k = some s.citation := by
  rw [slot?, predict_eq]
  cases number? k with
  | none => simp
  | some n => simpa using coordinate_iff c n s

theorem supported_cells :
    (allCells.filter fun cn => (coordinate cn.1 cn.2).isSome).length = 12 ∧
    (allCells.filter fun cn => (coordinate cn.1 cn.2).isNone).length = 9 := by decide

/-- Separate zero from the five unsupported oblique duals and the four
unsupported oblique plurals. Prediction itself still covers those nine. -/
theorem slot_missing_iff (c : Case) (k : Nat) :
    slot? c k = none ↔ k = 0 ∨
      (k = 2 ∧ c ≠ .nom ∧ c ≠ .acc) ∨
      (3 ≤ k ∧ c ≠ .nom ∧ c ≠ .acc ∧ c ≠ .instr) := by
  rw [slot?, ← (count_iff k).1, ← (count_iff k).2.2.1, ← (count_iff k).2.2.2]
  cases number? k with
  | none => simp
  | some n => cases c <;> cases n <;> decide

theorem direct_originals_eq_iff (k : Nat) :
    predict? .nom k = predict? .acc k ↔ k = 0 := by
  rw [predict_eq, predict_eq, ← (count_iff k).1]
  cases number? k with
  | none => simp
  | some n => cases n <;> decide

/-!
## The direct cases and Fruit's nominative trace

The prediction and rewriting functions above never inspect Fruit. We now
read the trace for comparison. Only the nominative is a Fruit derivation.
For the accusative we compare the *substitutes* at the same stage, after
attaching a different original affix. This gives no accusative derivation
of later phonological steps.
-/

def trace? (k : Nat) : Option Fruit.Trace := (Fruit.number? k).map Fruit.trace

def toCount : Fruit.Number → Count
  | .singular => .sg
  | .dual => .du
  | .plural => .pl

-- connects: Panini.Batch.B014 | Panini.Fruit | number_eq_fruit | The general triplet selector and the count used to run Fruit choose the same column, also rejecting zero.
theorem number_eq_fruit (k : Nat) :
    number? k = (Fruit.number? k).map toCount := by
  match k with
  | 0 | 1 | 2 | _ + 3 => rfl

-- coverage: 4.1.2 | trace_head | A count predicts exactly the attached citation in the first step of the nominative Fruit trace.
-- connects: Panini.Batch.B063 | Panini.Fruit | trace_head | Compare all first-row citations with the actual initial rule and ending.
-- connects: Panini.Batch.B014 | Panini.FruitAgreement | trace_head | Connect arbitrary counts to the first step of the trace via the attachment theorem.
theorem trace_head (k : Nat) :
    ((trace? k).bind List.head?).map (fun e => (e.1, e.2.ending.text)) =
      (predict? .nom k).map (fun x => (Fruit.Rule.attach, x)) := by
  rw [predict_eq, number_eq_fruit, trace?]
  cases Fruit.number? k with
  | none => rfl
  | some n =>
    change (Fruit.trace n).head?.map (fun e => (e.1, e.2.ending.text)) = _
    rw [FruitAgreement.same_attachment]
    cases n <;> rfl

def directCase : B160.Direct → Case
  | .nom => .nom
  | .acc => .acc

-- connects: Panini.Batch.B063 | Panini.FruitAgreement | nominative_slot | Translate the predicted nominative slot to the slot used by the agreement test.
theorem nominative_slot (k : Nat) :
    slot? .nom k = (Fruit.number? k).map FruitAgreement.slot := by
  rw [slot?, number_eq_fruit]
  cases Fruit.number? k with
  | none => rfl
  | some n => cases n <;> rfl

-- connects: Panini.Batch.B063 | Panini.Batch.B160 | direct_syncretism | Distinct direct-case slots of a neuter converge at substitution for every count.
theorem direct_syncretism (w : B160.Word) (kind : B160.Kind) (d : B160.Direct) (k : Nat) :
    rewrite? ⟨w, kind, true⟩ (directCase d) k = rewrite? ⟨w, kind, true⟩ .nom k := by
  cases d with
  | nom => rfl
  | acc =>
    unfold rewrite? slot?
    cases number? k with
    | none => rfl
    | some n =>
      have h (m : B160.Count) := congrArg some
        (B160.neuterSyncretism .ordinary w kind m).symm
      cases n with
      | sg => exact h .sg
      | du => exact h .du
      | pl => exact h .pl

/-- Requiring equality for every count and both direct cases recovers
exactly the three conditions in the feature model of FruitAgreement.
The converse needs only the first three positive nominative observations. -/
-- connects: Panini.Batch.B160 | Panini.FruitAgreement | agreement_iff | Characterize agreement for both direct cases and every count, allowing numeral overrides as counterexamples.
theorem agreement_iff (b : B160.Nominal) :
    (∀ d k, rewrite? b (directCase d) k = (trace? k).map FruitAgreement.replacements) ↔
      b.neuter = true ∧ b.stem.getLast? = some 'a' ∧
        B160.numeralPlural b.stem b.kind = none := by
  constructor
  · intro h
    apply (FruitAgreement.agreement_iff b).mp
    intro n
    cases n with
    | singular => exact Option.some.inj (h .nom 1)
    | dual => exact Option.some.inj (h .nom 2)
    | plural => exact Option.some.inj (h .nom 3)
  · rintro hb d k
    have h := (FruitAgreement.agreement_iff b).mpr hb
    rcases b with ⟨w, kind, gender⟩
    have hg : gender = true := hb.1
    subst gender
    rw [direct_syncretism, rewrite?, nominative_slot, trace?]
    cases Fruit.number? k with
    | none => rfl
    | some n => exact congrArg some (h n)

def common (w : B160.Word) : B160.Nominal := ⟨w, .common, true⟩

-- connects: Panini.Batch.B160 | Panini.Fruit | trace_replacements | Compare both direct-case rewrite lists to all replacement steps recorded in the nominative trace for ordinary neuter short-a stems.
theorem trace_replacements (w : B160.Word) (ha : w.getLast? = some 'a')
    (d : B160.Direct) (k : Nat) :
    rewrite? (common w) (directCase d) k = (trace? k).map FruitAgreement.replacements :=
  (agreement_iff (common w)).mpr ⟨rfl, ha, rfl⟩ d k

/-- Recover the number class from a replacement. The two direct cases now
share all three results. The long and short vowel citations stay distinct. -/
-- coverage: 7.1.24 | replacement_iff | In either direct case of a common short-a neuter the substitute am identifies count one.
-- coverage: 7.1.19 | replacement_iff | Under the same assumptions long śī identifies count two.
-- coverage: 7.1.20 | replacement_iff | Under the same assumptions short śi identifies the entire range of counts from three up.
-- connects: Panini.Batch.B014 | Panini.Batch.B160 | replacement_iff | Invert the direct-case substitutions to recover the original number class.
theorem replacement_iff (w : B160.Word) (ha : w.getLast? = some 'a')
    (d : B160.Direct) (k : Nat) (x : String) :
    rewrite? (common w) (directCase d) k = some [.replace x] ↔
      (k = 1 ∧ x = "am") ∨ (k = 2 ∧ x = "śī") ∨ (3 ≤ k ∧ x = "śi") := by
  rw [trace_replacements w ha]
  match k with
  | 0 => simp [trace?, Fruit.number?]
  | 1 =>
    change some [B160.Ending.replace "am"] = _ ↔ _
    simp [eq_comm]
  | 2 =>
    change some [B160.Ending.replace "śī"] = _ ↔ _
    simp [eq_comm]
  | _ + 3 =>
    change some [B160.Ending.replace "śi"] = _ ↔ _
    simp
    exact eq_comm

def replacement : Fruit.Number → String
  | .singular => "am"
  | .dual => "śī"
  | .plural => "śi"

/-- For a stem accepted by Fruit, the predicted replacement in either
direct case identifies the same number as the completed nominative word.
This test uses Fruit's whole-stem guard, including its ṇatva restriction. -/
-- connects: Panini.Fruit | Panini.FruitAgreement | surface_iff | Match predicted replacements to generated nominative forms for every accepted stem and count.
-- connects: Panini.Batch.B160 | Panini.Fruit | surface_iff | An observed direct substitute identifies a generated nominative form in the shared domain.
theorem surface_iff {stem base : String} (h : Fruit.base? stem = some base)
    (d : B160.Direct) (k : Nat) (n : Fruit.Number) :
    rewrite? (common stem.data) (directCase d) k = some [.replace (replacement n)] ↔
      Fruit.derive? stem k = some (Fruit.form base n) := by
  rw [Fruit.derive_iff h, common, direct_syncretism, rewrite?, nominative_slot]
  cases Fruit.number? k with
  | none => simp
  | some m =>
    have ha := FruitAgreement.accepted_agreement h m
    unfold FruitAgreement.Agrees at ha
    simp only [Option.map_some, Option.map, ha]
    cases m <;> cases n <;> decide

theorem examples :
    attach? (.plain "phala") .nom 2 = some (.plain "phala", .nominal "au") ∧
    predict? .acc 2 = some "auṭ" ∧
    rewrite? (common "phala".data) .acc 2 = some [.replace "śī"] ∧
    rewrite? (common "phala".data) .nom 17 = some [.replace "śi"] ∧
    casesFor 2 "bhyām" = [.instr, .dat, .abl] ∧
    casesFor 2 "os" = [.gen, .loc] ∧ casesFor 4 "bhyas" = [.dat, .abl] ∧
    casesFor 1 "bhyām" = [] ∧ casesFor 0 "su" = [] ∧
    attach? (.root "bhū") .nom 1 = none ∧
    predict? .dat 2 = some "bhyām" ∧ rewrite? (common "phala".data) .dat 2 = none ∧
    rewrite? (common "phala".data) .nom 0 = none ∧ trace? 0 = none := by decide

end Panini.Integration.NumberCase
