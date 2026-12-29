import Panini.Derivation.CaseRealization

/-!
# Recovering the dative from a dependent, 2.3.11–20

The Kāśikāvṛtti on 2.3.1, 11–20, 46 and 73 supplies the contrasts and
examples. In particular, 2.3.16 comments on svasti in a blessing, 17
qualifies the animacy condition and 20 contrasts predication of the part
with predication of its owner.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/03/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.17.htm

The caller supplies a single proposed analysis of one independent nominal.
We distinguish marks of the same kāraka occurrence from unrelated marks.
As in Grammar.Roles, when that entire relation has been expressed we
assume only intrinsic nominal information remains. The other constructions
have their own link to a nominal, independent of marks on event roles.
A failed link supplies no case. We neither infer semantic compatibility
from a string nor combine several competing dependencies on one token.

Inflection uses ordinary masculine and neuter short-a stems at pause,
positive cardinal counts, no address, sandhi with the next word or accent.
The comparison term in 17 has a closed lexicon, since the sense and the
actual noun cannot be chosen independently. We retain B024's boat and dog
in the semantic test but leave their inflection outside this paradigm.
Other nouns, including the stem of an action derivative, are supplied
with their lexical and semantic analysis already established.
-/

namespace Panini.Derivation.DativeContrasts

open Panini.Batch Panini.Grammar Panini.Integration
open B063 (Case Count)
open Paradigm (Cell Gender)
open CaseRealization (generate analyze)

structure Noun where
  stem : String
  gender : Gender
  deriving DecidableEq, Repr

def comparisonNoun : B024.Comparison → Option Noun
  | .straw => some ⟨"tṛṇa", .neuter⟩
  | .chaff => some ⟨"busa", .neuter⟩
  | .food => some ⟨"anna", .neuter⟩
  | .crow => some ⟨"kāka", .masc⟩
  | .jackal => some ⟨"śṛgāla", .masc⟩
  | .boat | .dog => none

structure Frame where
  event : Nat
  dependent : Nat
  target : Nat
  marks : List B024.Mark
  deriving Repr

def Frame.slot (q : Frame) (r : B024.Role) : B024.Slot :=
  ⟨q.event, q.dependent, r⟩

/-- Use the six indeclinables, restricting alam to its relevant sense.
The final constructor ranges over B027's seven literal stems, in IAST.
For those stems we presuppose a residual relation. -/
inductive Head where
  | namas | svasti | svaha | svadha | vasat
  | alam (sufficiency : Bool)
  | good (stem : String)
  deriving Repr

/-- A prati dependent is the original term. In the thinking construction
it is the comparison term, never the addressee. The subordinate object
belongs to the potentially omitted verb. A limb is the queried body part. -/
inductive Reading where
  | prati (repayment : Bool)
  | motion (bodily traversed : Bool)
  | recipient
  | subordinate (goal overt : Bool)
  | action (actionNoun infinitival : Bool)
  | formula (head : Head) (wish : Bool)
  | thinking (v : B024.ThinkingStem) (disdain : Bool) (term : B024.Comparison)
  | agent | instrument
  | companion (word : String) (principal : Nat)
  | limb (owner subject : Nat) (impaired : Bool)
  deriving Repr

def fits (a : Noun) : Reading → Bool
  | .thinking _ _ term => decide (comparisonNoun term = some a)
  | _ => true

def governed (q : Frame) (gov : B024.Governor) : List Case :=
  (B024.govern gov q.dependent q.target).map Roles.localRow

def formulaCases (q : Frame) (wish : Bool) : Head → List Case
  | .namas => governed q (.lexical "नमः" false)
  | .svasti => governed q (.lexical "स्वस्ति" false)
  | .svaha => governed q (.lexical "स्वाहा" false)
  | .svadha => governed q (.lexical "स्वधा" false)
  | .vasat => governed q (.lexical "वषट्" false)
  | .alam b => governed q (.lexical "अलम्" b)
  | .good w =>
    if q.dependent = q.target ∧ w ∈ B027.blessingStems then
      (B027.residualCases w wish).map CaseRealization.lateRow
    else []

def candidates (q : Frame) : Reading → Roles.Choices
  | .prati b => fun _ =>
      governed q (.particle .prati (if b then .repayment else .substitution))
  | .motion b p => Roles.rows q.marks (q.slot .karman) (.motion b p)
  | .recipient => Roles.rows q.marks (q.slot .sampradana) .plain
  | .subordinate g v => Roles.rows q.marks (q.slot .karman) (.subordinate g v)
  | .action a p => fun _ => governed q (.derivative a p)
  | .formula h w => fun _ => formulaCases q w h
  | .thinking v d t => Roles.rows q.marks (q.slot .karman) (.thinking v d t)
  | .agent => Roles.rows q.marks (q.slot .kartr) .plain
  | .instrument => Roles.rows q.marks (q.slot .karana) .plain
  | .companion w p => fun _ => governed q (.companion w p)
  | .limb o s i => fun _ =>
      (B025.evidenceCases (.limb q.dependent o s i)).map CaseRealization.middleRow

def rows (q : Frame) (a : Noun) (r : Reading) : Roles.Choices :=
  fun n => if q.dependent = q.target ∧ fits a r then candidates q r n else []

def forms (q : Frame) (a : Noun) (r : Reading) (k : Nat) : List (Cell × String) :=
  generate (rows q a r) a.stem a.gender k

def recover (q : Frame) (a : Noun) (r : Reading) (w : String) : List Cell :=
  analyze (rows q a r) a.stem a.gender w

/-! ## An independent description of the alternatives -/

inductive Outcome where
  | blocked | intrinsic | direct | dative | instrumental | ablative | genitive
  | accDat | genDat
  deriving DecidableEq, Repr

def Outcome.cases : Outcome → List Case
  | .blocked => []
  | .intrinsic => [.nom]
  | .direct => [.acc]
  | .dative => [.dat]
  | .instrumental => [.instr]
  | .ablative => [.abl]
  | .genitive => [.gen]
  | .accDat => [.acc, .dat]
  | .genDat => [.gen, .dat]

def afterMarks (q : Frame) (role : B024.Role) (o : Outcome) : Outcome :=
  if B024.expressed q.marks (q.slot role) then .intrinsic else o

def blessing (wish : Bool) : Head → Outcome
  | .good w =>
    if w ∈ B027.blessingStems then (if wish then .genDat else .genitive) else .blocked
  | .alam false => .blocked
  | _ => .dative

def comparison (v : B024.ThinkingStem) (d : Bool) (t : B024.Comparison) : Outcome :=
  if v = .manyate ∧ d = true ∧ (t = .straw ∨ t = .chaff ∨ t = .dog)
  then .accDat else .direct

def classify (q : Frame) : Reading → Outcome
  | .prati _ => .ablative
  | .motion b p => afterMarks q .karman (if b && !p then .accDat else .direct)
  | .recipient => afterMarks q .sampradana .dative
  | .subordinate g v => afterMarks q .karman (if g && !v then .dative else .direct)
  | .action a p => if a && p then .dative else .blocked
  | .formula h w => blessing w h
  | .thinking v d t => afterMarks q .karman (comparison v d t)
  | .agent => afterMarks q .kartr .instrumental
  | .instrument => afterMarks q .karana .instrumental
  | .companion w p =>
      if p ≠ q.dependent ∧ (w = "सह" ∨ w = "सार्धम्") then .instrumental else .blocked
  | .limb o s i =>
      if i = true ∧ o = s ∧ q.dependent ≠ s then .instrumental else .blocked

def predict (q : Frame) (a : Noun) (r : Reading) : Outcome :=
  if q.dependent = q.target ∧ fits a r then classify q r else .blocked


-- coverage: 2.3.16 | formula_eq | The six linked indeclinables, including svasti in a blessing, require dative alone when alam has the sufficiency reading.
-- coverage: 2.3.73 | formula_eq | The seven literal stems in a residual relation add dative beside genitive only in a blessing.
-- connects: Panini.Batch.B024 | Panini.Batch.B027 | formula_eq | Separate the exclusive dative of svasti from the optional dative of the seven blessing words.
theorem formula_eq (q : Frame) (h : q.dependent = q.target) (wish : Bool) (w : Head) :
    formulaCases q wish w = (blessing wish w).cases := by
  cases w with
  | good s =>
    by_cases hs : s ∈ B027.blessingStems
    · simp only [formulaCases, h, hs, and_self, ↓reduceIte, blessing, B027.blessing_options s hs]
      cases wish <;> rfl
    · simp [formulaCases, blessing, hs, Outcome.cases]
  | alam b =>
    cases b <;>
      simp only [formulaCases, governed, B024.govern, B024.guarded, h, decide_true, ↓reduceIte] <;>
      rfl
  | _ => simp only [formulaCases, governed, B024.govern, B024.guarded, h, decide_true,
      ↓reduceIte] <;> rfl

private theorem core (q : Frame) (role : B024.Role) (u : B024.ObjectUse) (o : Outcome)
    (n : B026.Count) (casesEq : (B024.roleCases role u).map Roles.localRow = o.cases) :
    Roles.rows q.marks (q.slot role) u n = (afterMarks q role o).cases := by
  cases h : B024.expressed q.marks (q.slot role) <;>
    simp only [Roles.rows, B024.assign, afterMarks, h, Bool.false_eq_true, ↓reduceIte]
  · exact casesEq
  · rfl

private theorem local_eq (q : Frame) (h : q.dependent = q.target) (r : Reading)
    (n : B026.Count) : candidates q r n = (classify q r).cases := by
  cases r with
  | prati b =>
    cases b <;> simp only [candidates, governed, B024.govern, B024.guarded, h, decide_true,
      ↓reduceIte] <;> rfl
  | motion b p =>
    apply core
    cases b <;> cases p <;> rfl
  | recipient | agent | instrument => apply core; rfl
  | subordinate g v =>
    apply core
    cases g <;> cases v <;> rfl
  | action a p =>
    cases a <;> cases p <;>
      simp only [candidates, governed, B024.govern, B024.guarded, h, decide_true, ↓reduceIte] <;>
      rfl
  | formula head wish => exact formula_eq q h wish head
  | thinking v d term =>
    apply core
    cases v <;> cases d <;> cases term <;> rfl
  | companion w p =>
    simp [candidates, governed, B024.govern, B024.guarded, h, classify, ne_comm]
    split <;> rfl
  | limb o s i =>
    simp only [candidates, classify, B025.evidenceCases]
    by_cases ho : o = s
    · subst o
      split <;> rfl
    · simp [ho, Outcome.cases]

-- coverage: 2.3.11 | rows_eq | Both prati readings place the ablative on the linked original only.
-- coverage: 2.3.12 | rows_eq | Unexpressed bodily destination outside the traversed path gives both cases.
-- coverage: 2.3.13 | rows_eq | The recipient takes dative subject to the same-slot expression check.
-- coverage: 2.3.14 | rows_eq | In the omitted goal construction dative replaces the ordinary object case.
-- coverage: 2.3.15 | rows_eq | Both action-noun status and infinitival sense are necessary here.
-- coverage: 2.3.17 | rows_eq | The optional dative for a disparaging comparison depends on stem, comparison noun, and expression.
-- coverage: 2.3.18 | rows_eq | Both agent and instrument have the instrumental unless their own slot has already been expressed.
-- coverage: 2.3.19 | rows_eq | The dependent of saha or sārdham must differ from the principal.
-- coverage: 2.3.20 | rows_eq | Instrumental marks an impaired part characterizing its owner and excludes predication of that part itself.
-- connects: Panini.Batch.B024 | Panini.Batch.B025 | rows_eq | Exact case lists for a shared target include the distinct instrumental tests of accompaniment and bodily defect.
theorem rows_eq (q : Frame) (a : Noun) (r : Reading) (n : B026.Count) :
    rows q a r n = (predict q a r).cases := by
  unfold rows predict
  split
  · rename_i h
    exact local_eq q h.1 r n
  · rfl


/-! ## The inverse keeps the case even in a syncretic cell -/

-- connects: Panini.Derivation.CaseRealization | Panini.Grammar.Paradigm | realized_iff | On a supported stem the actual spelling must pass both the semantic test and the appropriate paradigm cell.
theorem realized_iff (q : Frame) (a : Noun) (r : Reading) (k : Nat)
    {b : String} (hb : Retroflex.base? a.stem = some b) (c : Case) (n : Count) (w : String) :
    ((c, n), w) ∈ forms q a r k ↔
      NumberCase.number? k = some n ∧ w ∈ Paradigm.forms b a.gender c n ∧
        c ∈ (predict q a r).cases := by
  simp only [forms, CaseRealization.generate_iff, CaseRealization.mem_analyze,
    Paradigm.analyze, hb, Paradigm.mem_search_iff, rows_eq]

private theorem separate (o : Outcome) (g : Gender) (n : Count) :
    ∀ c ∈ o.cases,
      (Paradigm.readings g c n).filter (fun cn => o.cases.contains cn.1) = [(c, n)] := by
  cases o <;> cases g <;> cases n <;> decide

/-- No two simultaneous alternatives in this fragment share a form. Both
the case and the number are recoverable when the proposed reading is fixed,
even with no prior number information in the inverse. -/
-- connects: Panini.Grammar.Paradigm | Panini.Derivation.CaseRealization | unique_inverse | Each generated word recovers just its own case and number, including both ablative pause spellings.
theorem unique_inverse (q : Frame) (a : Noun) (r : Reading) (k : Nat)
    (c : Case) (n : Count) (w : String) :
    ((c, n), w) ∈ forms q a r k ↔
      NumberCase.number? k = some n ∧ recover q a r w = [(c, n)] := by
  rw [forms, CaseRealization.generate_iff]
  apply and_congr_right
  intro _
  constructor
  · intro hm
    rw [CaseRealization.mem_analyze, rows_eq] at hm
    obtain ⟨hw, hc⟩ := hm
    cases hb : Retroflex.base? a.stem with
    | none => simp [Paradigm.analyze, hb] at hw
    | some b =>
      simp only [Paradigm.analyze, hb, Paradigm.mem_search_iff] at hw
      simp only [recover, analyze, Paradigm.analyze_exact hb hw, rows_eq]
      exact separate _ _ _ c hc
  · intro h
    change (c, n) ∈ recover q a r w
    rw [h]
    exact List.mem_cons_self

/-- Interpret a spelling known to occur somewhere in the dative row.
For a different analysis of the same noun it can be instrumental in the
dual, or ablative in the dual or plural. -/
def Outcome.readDative (o : Outcome) (n : Count) : List Cell :=
  match o with
  | .dative | .accDat | .genDat => [(.dat, n)]
  | .instrumental => if n = .du then [(.instr, n)] else []
  | .ablative => if n = .sg then [] else [(.abl, n)]
  | _ => []

-- connects: Panini.Grammar.Paradigm | Panini.Derivation.CaseRealization | read_dative | All analyses of a dative-shaped form under a fixed reading, including instrumental and ablative rivals.
theorem read_dative (q : Frame) (a : Noun) (r : Reading)
    {b w : String} {n : Count} (hb : Retroflex.base? a.stem = some b)
    (hw : w ∈ Paradigm.forms b a.gender .dat n) :
    recover q a r w = (predict q a r).readDative n := by
  simp only [recover, analyze, Paradigm.analyze_exact hb hw, rows_eq]
  cases predict q a r <;> cases a.gender <;> cases n <;> decide

/-- Filter hypotheses supplied by a caller without losing which competing
analysis licenses which parse. -/
def interpretations (q : Frame) (a : Noun) (rs : List Reading) (w : String) :
    List (Reading × Cell) :=
  rs.flatMap fun r => (recover q a r w).map (r, ·)

theorem interpretations_iff (q : Frame) (a : Noun) (rs : List Reading)
    (r : Reading) (c : Case) (m : Count)
    {b w : String} {n : Count} (hb : Retroflex.base? a.stem = some b)
    (hw : w ∈ Paradigm.forms b a.gender .dat n) :
    (r, c, m) ∈ interpretations q a rs w ↔
      r ∈ rs ∧ m = n ∧
        ((c = .dat ∧ .dat ∈ (predict q a r).cases) ∨
         (c = .instr ∧ n = .du ∧ predict q a r = .instrumental) ∨
         (c = .abl ∧ n ≠ .sg ∧ predict q a r = .ablative)) := by
  have mem : (r, c, m) ∈ interpretations q a rs w ↔
      r ∈ rs ∧ (c, m) ∈ recover q a r w := by
    simp [interpretations]
  rw [mem, read_dative q a r hb hw]
  apply and_congr_right
  intro _
  cases predict q a r <;> cases n <;>
    simp [Outcome.readDative, Outcome.cases, and_comm]


/-! ## Expression of a role and the comparison object -/

/-- A mark on this participant and event can still have the wrong role. -/
def marked (q : Frame) (role : B024.Role) (via : B024.Exponent) : Frame :=
  {q with marks := ⟨q.slot role, via⟩ :: q.marks}

-- coverage: 2.3.1 | mark_effect | A new mark affects just the matching role, and ordinary sup leaves its expression status unchanged.
theorem mark_effect (q : Frame) (r s : B024.Role) (v : B024.Exponent) (o : Outcome) :
    afterMarks (marked q r v) s o =
      if r = s ∧ v ≠ .sup then .intrinsic else afterMarks q s o := by
  simp only [afterMarks, marked, Frame.slot, B024.expressed, List.any_cons, Bool.or_eq_true,
    decide_eq_true_eq, B024.Slot.mk.injEq, true_and]
  by_cases h : r = s ∧ v ≠ .sup <;> simp only [h, true_or, false_or, ↓reduceIte]
  simp [h.2]

-- coverage: 2.3.17 | thinking_dative | Of the supported terms, precisely straw and chaff allow a dative word with manyate in disdain, on an unexpressed object.
-- connects: Panini.Batch.B024 | Panini.Grammar.Paradigm | thinking_dative | The semantic exceptions and lexical matches are tested against a complete inflected dative.
theorem thinking_dative (q : Frame) (a : Noun) (v : B024.ThinkingStem)
    (d : Bool) (t : B024.Comparison) {b w : String} {n : Count}
    (hb : Retroflex.base? a.stem = some b) (hw : w ∈ Paradigm.forms b a.gender .dat n) :
    recover q a (.thinking v d t) w = [(.dat, n)] ↔
      (q.dependent = q.target ∧ comparisonNoun t = some a) ∧
        (¬ ∃ m ∈ q.marks, m.slot = q.slot .karman ∧ m.via ≠ .sup) ∧
        v = .manyate ∧ d = true ∧ (t = .straw ∨ t = .chaff) := by
  rw [read_dative q a _ hb hw, ← B024.expressed_iff]
  simp only [predict, fits, decide_eq_true_eq, classify, afterMarks]
  split
  · rename_i h
    simp only [h, true_and]
    cases he : B024.expressed q.marks (q.slot .karman) with
    | true => simp [Outcome.readDative]
    | false =>
      have hd : t ≠ .dog := by
        rintro rfl
        exact nomatch h.2
      simp [comparison, hd]
      split <;> simp_all [Outcome.readDative]
  · rename_i h
    simp [h, Outcome.readDative]

private theorem direct_readings (o : Outcome) (g : Gender) (n : Count) :
    let found := (Paradigm.readings g .acc n).filter fun cn => o.cases.contains cn.1
    ((o = .direct ∨ o = .accDat) → found = [(.acc, n)]) ∧
    (o = .intrinsic → found = if g = .neuter ∨ n = .du then [(.nom, n)] else []) := by
  cases o <;> cases g <;> cases n <;> decide

/-- The old accusative spelling can survive an added exponent of the
same object. The interpretation then changes to nominative. -/
-- coverage: 2.3.1 | suppressed_comparison | Exact survival of the old direct spelling when the comparison role becomes expressed.
-- coverage: 2.3.46 | suppressed_comparison | With only intrinsic content left the separate nominal is nominative, sharing the former accusative in neuters and masculine duals.
-- connects: Panini.Grammar.Roles | Panini.Grammar.Paradigm | suppressed_comparison | Case suppression is visible in the word just when the direct cases differ.
theorem suppressed_comparison (q : Frame) (a : Noun) (v : B024.ThinkingStem)
    (d : Bool) (t : B024.Comparison) (via : B024.Exponent) (hv : via ≠ .sup)
    (h : q.dependent = q.target) (ha : comparisonNoun t = some a)
    (he : B024.expressed q.marks (q.slot .karman) = false)
    {b w : String} {n : Count} (hb : Retroflex.base? a.stem = some b)
    (hw : w ∈ Paradigm.forms b a.gender .acc n) :
    recover q a (.thinking v d t) w = [(.acc, n)] ∧
    recover (marked q .karman via) a (.thinking v d t) w =
      if a.gender = .neuter ∨ n = .du then [(.nom, n)] else [] := by
  simp only [recover, analyze, Paradigm.analyze_exact hb hw, rows_eq]
  constructor
  · apply (direct_readings _ _ _).1
    simp [predict, fits, ha, h, classify, afterMarks, he]
    unfold comparison
    split <;> simp
  · apply (direct_readings _ _ _).2
    have h' : (marked q .karman via).dependent = (marked q .karman via).target := h
    simp [predict, fits, ha, h', classify, mark_effect, hv]


/-! ## Comparing analyses of one dependent -/

/-- A linked blessing word in the seven-stem sample allows precisely one
extra spelling beside the one licensed under svasti. -/
-- connects: Panini.Batch.B027 | Panini.Derivation.CaseRealization | blessing_forms | The two readings of the dependent are realized through the common inflector at the same count.
theorem blessing_forms (q : Frame) (a : Noun) (h : q.dependent = q.target)
    (s : String) (hs : s ∈ B027.blessingStems) {b : String}
    (hb : Retroflex.base? a.stem = some b) {k : Nat} {n : Count}
    (hk : NumberCase.number? k = some n) :
    forms q a (.formula .svasti true) k =
      [((.dat, n), Paradigm.form b a.gender .dat n)] ∧
    forms q a (.formula (.good s) true) k =
      [((.gen, n), Paradigm.form b a.gender .gen n), ((.dat, n), Paradigm.form b a.gender .dat n)] ∧
    Paradigm.form b a.gender .gen n ≠ Paradigm.form b a.gender .dat n := by
  have singleton (c : Case) (hc : c ≠ .abl) :
      Paradigm.forms b a.gender c n = [Paradigm.form b a.gender c n] := by
    have hl : (Paradigm.forms b a.gender c n).length = 1 := by
      simp [Paradigm.alternatives, hc]
    obtain ⟨w, hw⟩ := List.length_eq_one_iff.mp hl
    have hm := Paradigm.form_mem b a.gender c n
    rw [hw, List.mem_singleton] at hm
    rw [hw, hm]
  refine ⟨?_, ?_, ?_⟩
  · simp [forms, generate, hb, hk, rows_eq, predict, h, fits, classify, blessing, Outcome.cases,
      singleton .dat (by decide)]
  · simp [forms, generate, hb, hk, rows_eq, predict, h, fits, classify, blessing, hs, Outcome.cases,
      singleton .dat (by decide), singleton .gen (by decide)]
  · intro he
    have e := Paradigm.form_mem b a.gender .gen n
    rw [he, ← Paradigm.mem_search_iff, Paradigm.search_exact (Paradigm.form_mem b a.gender .dat n)] at e
    cases a.gender <;> cases n <;> simp [Paradigm.readings] at e

/-- These are separate candidate analyses of one spelling. The dative need
not be obligatory. It must be licensed under the first analysis. -/
-- coverage: 2.3.11 | triple_iff | The original in either prati relation can share a dative and companion spelling precisely in the dual under the stated link conditions.
-- coverage: 2.3.19 | triple_iff | The linked companion must be nonprincipal even when its instrumental spelling coincides with a dative and an ablative.
-- connects: Panini.Batch.B024 | Panini.Grammar.Paradigm | triple_iff | Infer the exact count and the lexical conditions for three distinct analyses of one word.
theorem triple_iff (q : Frame) (a : Noun) (r : Reading) (k : Nat)
    (repayment : Bool) (word : String) (p : Nat) {b : String}
    (hb : Retroflex.base? a.stem = some b) :
    (∃ n w, ((.dat, n), w) ∈ forms q a r k ∧
      ((.abl, n), w) ∈ forms q a (.prati repayment) k ∧
      ((.instr, n), w) ∈ forms q a (.companion word p) k) ↔
      k = 2 ∧ .dat ∈ (predict q a r).cases ∧ q.dependent = q.target ∧
        p ≠ q.dependent ∧ (word = "सह" ∨ word = "सार्धम्") := by
  constructor
  · rintro ⟨n, w, hd, _, hi⟩
    rw [realized_iff q a r k hb] at hd
    rw [realized_iff q a _ k hb] at hi
    have hm := (Paradigm.syncretism_iff b a.gender .dat .instr n n).mp ⟨w, hd.2.1, hi.2.1⟩
    have hn : n = .du := by
      cases n <;> cases a.gender <;> simp [Paradigm.readings] at hm ⊢
    subst n
    refine ⟨(NumberCase.count_iff k).2.2.1.mp hd.1, hd.2.2, ?_⟩
    have hh := hi.2.2
    simp only [predict, fits, and_true, classify] at hh
    split at hh
    · rename_i h
      split at hh
      · exact ⟨h, by assumption⟩
      · contradiction
    · contradiction
  · rintro ⟨rfl, hd, h, hp, hw⟩
    have hm := Paradigm.form_mem b a.gender .dat .du
    refine ⟨.du, _, (realized_iff q a r 2 hb _ _ _).mpr ⟨rfl, hm, hd⟩, ?_, ?_⟩
    · rw [unique_inverse, read_dative q a _ hb hm]
      simp [predict, fits, h, classify, Outcome.readDative]
      rfl
    · rw [unique_inverse, read_dative q a _ hb hm]
      simp [predict, fits, ← h, hp, hw, classify, Outcome.readDative]
      rfl


/-! ## Words at pause, including the Kāśikā's contrasts -/

theorem motion_and_purpose :
    let q : Frame := ⟨7, 4, 4, []⟩
    let village : Noun := ⟨"grāma", .masc⟩
    let fuel : Noun := ⟨"edha", .masc⟩
    forms q village (.motion true false) 1 =
      [((.acc, .sg), "grāmam"), ((.dat, .sg), "grāmāya")] ∧
    forms q village (.motion false false) 1 = [((.acc, .sg), "grāmam")] ∧
    forms q fuel (.subordinate true false) 3 = [((.dat, .pl), "edhebhyaḥ")] ∧
    forms q fuel (.subordinate true true) 3 = [((.acc, .pl), "edhān")] ∧
    forms q ⟨"pāka", .masc⟩ (.action true true) 1 = [((.dat, .sg), "pākāya")] ∧
    forms q ⟨"pāka", .masc⟩ (.action true false) 1 = [] := by decide +kernel

theorem invocation_and_blessing :
    let q : Frame := ⟨7, 4, 4, []⟩
    let man : Noun := ⟨"devadatta", .masc⟩
    forms q ⟨"deva", .masc⟩ (.formula .namas false) 4 = [((.dat, .pl), "devebhyaḥ")] ∧
    forms q ⟨"malla", .masc⟩ (.formula (.alam true) false) 1 = [((.dat, .sg), "mallāya")] ∧
    forms q ⟨"malla", .masc⟩ (.formula (.alam false) false) 1 = [] ∧
    forms q man (.formula .svasti true) 1 = [((.dat, .sg), "devadattāya")] ∧
    forms q man (.formula (.good "bhadra") true) 1 =
      [((.gen, .sg), "devadattasya"), ((.dat, .sg), "devadattāya")] ∧
    forms q man (.formula (.good "bhadra") false) 1 = [((.gen, .sg), "devadattasya")] := by
  decide +kernel

theorem comparison_words :
    let q : Frame := ⟨7, 4, 4, []⟩
    let straw : Noun := ⟨"tṛṇa", .neuter⟩
    let r : Reading := .thinking .manyate true .straw
    forms q straw r 1 = [((.acc, .sg), "tṛṇam"), ((.dat, .sg), "tṛṇāya")] ∧
    forms (marked q .karman .krt) straw r 1 = [((.nom, .sg), "tṛṇam")] ∧
    forms q straw (.thinking .manute true .straw) 1 = [((.acc, .sg), "tṛṇam")] ∧
    forms q ⟨"anna", .neuter⟩ (.thinking .manyate true .food) 1 = [((.acc, .sg), "annam")] ∧
    forms q ⟨"anna", .neuter⟩ r 1 = [] ∧
    forms q ⟨"śvan", .masc⟩ (.thinking .manyate true .dog) 1 = [] := by decide +kernel

theorem linked_obliques :
    let q : Frame := ⟨7, 4, 4, []⟩
    let son : Noun := ⟨"putra", .masc⟩
    let foot : Noun := ⟨"pāda", .masc⟩
    forms q son (.companion "सह" 9) 1 = [((.instr, .sg), "putreṇa")] ∧
    forms q son (.companion "सह" 4) 1 = [] ∧
    forms q foot (.limb 9 9 true) 1 = [((.instr, .sg), "pādena")] ∧
    forms q foot (.limb 9 4 true) 1 = [] ∧
    forms q ⟨"tila", .masc⟩ (.prati true) 3 = [((.abl, .pl), "tilebhyaḥ")] ∧
    forms {q with target := 8} son .recipient 1 = [] := by decide +kernel

theorem competing_readings :
    let q : Frame := ⟨7, 4, 4, []⟩
    let son : Noun := ⟨"putra", .masc⟩
    forms (marked q .kartr .ting) son .agent 1 = [((.nom, .sg), "putraḥ")] ∧
    forms (marked q .kartr .ting) son .recipient 1 = [((.dat, .sg), "putrāya")] ∧
    recover q son .recipient "putrābhyām" = [(.dat, .du)] ∧
    recover q son (.companion "सह" 9) "putrābhyām" = [(.instr, .du)] ∧
    recover q son (.prati false) "putrābhyām" = [(.abl, .du)] := by decide +kernel

end Panini.Derivation.DativeContrasts
