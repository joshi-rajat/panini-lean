import Panini.Batch.B024
import Panini.Batch.B099
import Panini.Derivation.Price
import Panini.Grammar.Paradigm

/-!
# From a road or a measured time to a taddhita

The source case belongs to the word in the paraphrase. The case and
count requested at the end belong to the referent of the derivative.
We work in ordinary usage and assume the lexical and semantic analyses.
Roads are singular here. We use nityam in its restrictive reading for
pathin. For the northern road we include the two senses given by the
Kāśikā, omitting vārttika extensions. Output words are isolated forms.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.74.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.75.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.76.htm
* https://sanskritvidya.com/panini/5/1/77
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.3.12.htm
-/

namespace Panini.Derivation.Journey

open Panini.Batch Panini.Grammar Panini.Integration

inductive Road where
  | yojana | pathin | northern
  deriving DecidableEq, Repr

inductive Reading where
  | goes (habitual : Bool)
  | brought
  deriving DecidableEq, Repr

def sense : Reading → B099.Sense
  | .goes h => .goes h
  | .brought => .brought

def restrictCase : B097.Vibhakti → B099.Vibhakti
  | .nom => .nom
  | .acc => .acc
  | .ins => .instr
  | .gen => .gen
  | _ => .other

/-- Use the replacement supplied by 5.1.76 before vṛddhi. The
nonhabitual ṣkan and northern ṭhañ reuse the earlier spelling rules. -/
def spellRoad : B099.Plan → Option String
  | .overt .skan => some (B098.render (.word "pathin") .skan)
  | .replace s .na => some (B098.grade s)
  | .overt .thanj => some (B098.render (.word "uttarapatha") .thanj)
  | _ => none

def roads (b : Road) (c : B097.Vibhakti) (r : Reading) : List String :=
  match b with
  | .yojana =>
    match r with
    | .goes h => B098.stems (Price.sup c) .ordinary (.word "yojana") (.goes h)
    | .brought => []
  | .pathin => (B099.derive .pathin (restrictCase c) (sense r)).filterMap spellRoad
  | .northern => (B099.derive .uttarapatha (restrictCase c) (sense r)).filterMap spellRoad

def expected : Road → Reading → String
  | .yojana, _ => "yaujanika"
  | .pathin, .goes true => "pāntha"
  | .pathin, _ => "pathika"
  | .northern, _ => "auttarapathika"

def licensed (b : Road) (c : B097.Vibhakti) (r : Reading) : Bool :=
  if b = .northern then c == .ins else c == .acc && r != .brought

-- coverage: 5.1.74 | roads_eq | Accusative yojana in the travel reading gives yaujanika.
-- coverage: 5.1.75 | roads_eq | Nonhabitual pathin in the accusative yields pathika.
-- coverage: 5.1.76 | roads_eq | Habitual use of that same road word replaces the base and gives pāntha.
-- coverage: 5.1.77 | roads_eq | Travelling and being brought by the northern road both give auttarapathika from an instrumental source.
-- connects: Panini.Batch.B098 | Panini.Batch.B099 | roads_eq | The later lexical plans are spelled by the earlier grade and ending operations.
-- connects: Panini.Derivation.Price | Panini.Batch.B099 | roads_eq | The full case input distinguishes the earlier accusative-only route from the instrumental road.
theorem roads_eq (b : Road) (c : B097.Vibhakti) (r : Reading) :
    roads b c r = if licensed b c r then [expected b r] else [] := by
  cases r with
  | brought => cases b <;> cases c <;> decide
  | goes h => cases h <;> cases b <;> cases c <;> decide

-- connects: Panini.Batch.B098 | Panini.Batch.B099 | extension | The earlier nonhabitual result agrees for every source case. The habitual reading adds exactly pāntha.
theorem extension (c : B097.Vibhakti) (h : Bool) :
    roads .pathin c (.goes h) =
      B098.stems (Price.sup c) .ordinary (.word "pathin") (.goes h) ++
      (if h ∧ c = .acc then ["pāntha"] else []) := by
  cases c <;> cases h <;> decide

def fromRole : B024.Vibhakti → B097.Vibhakti
  | .acc => .acc
  | .ins => .ins
  | .dat => .dat
  | .abl => .abl
  | .loc => .loc

/-- A traversed path as a motion object, with the normal expression
test on its own event and participant. -/
def traverse (marks : List B024.Mark) (event path : Nat) (h : Bool) :=
  (B024.assign marks ⟨event, path, .karman⟩ (.motion true true)).flatMap fun c =>
    roads .pathin (fromRole c) (.goes h)

-- coverage: 2.3.12 | traverse_eq | A path actually traversed as object gets no dative option in this bodily-motion construction.
-- connects: Panini.Batch.B024 | Panini.Batch.B099 | traverse_eq | Only an object slot still open for case supplies pathin to the habituality choice.
theorem traverse_eq (marks : List B024.Mark) (event path : Nat) (h : Bool) :
    let s : B024.Slot := ⟨event, path, .karman⟩
    let cs := B024.assign marks s (.motion true true)
    .dat ∉ cs ∧
    traverse marks event path h =
      if B024.expressed marks s then [] else [if h then "pāntha" else "pathika"] := by
  cases h <;> cases he : B024.expressed marks ⟨event, path, .karman⟩ <;>
    simp [traverse, B024.assign, he, B024.roleCases, B024.objectCases, B024.optionalDative,
      fromRole, roads_eq, licensed, expected]

/-! ## External inflection

Supply an ordinary masculine or neuter head suitable to the reading.
In particular the same adjective on the northern branch can describe
something that goes or something conveyed. Gender is an input.
-/

def inflect (stems : List String) (g : Paradigm.Gender) (outCase : B063.Case)
    (count : Nat) : List String :=
  stems.flatMap fun s => (Paradigm.derive? s g outCase count).getD []

theorem inflect_iff (stems : List String) (g : Paradigm.Gender) (outCase : B063.Case)
    (count : Nat) (w : String) :
    w ∈ inflect stems g outCase count ↔
      ∃ s ∈ stems, ∃ n, NumberCase.number? count = some n ∧
        (outCase, n) ∈ Paradigm.analyze s g w := by
  rw [inflect, List.mem_flatMap]
  apply exists_congr
  intro s
  rw [← Paradigm.derive_inverse_iff]
  cases Paradigm.derive? s g outCase count <;> simp

-- connects: Panini.Batch.B099 | Panini.Grammar.Paradigm | travel_iff | A generated word recovers both the road restriction and the requested outer case and number among its analyses.
theorem travel_iff (b : Road) (c : B097.Vibhakti) (r : Reading) (g : Paradigm.Gender)
    (outCase : B063.Case) (count : Nat) (w : String) :
    w ∈ inflect (roads b c r) g outCase count ↔
      licensed b c r ∧ ∃ n, NumberCase.number? count = some n ∧
        (outCase, n) ∈ Paradigm.analyze (expected b r) g w := by
  rw [inflect_iff, roads_eq]
  split <;> simp_all

/-- A classifier only for words already generated in this lexicon. -/
def recover (w : String) : Option (Road × Option Bool) :=
  match w.toList with
  | 'y' :: 'a' :: _ => some (.yojana, none)
  | 'p' :: 'a' :: _ => some (.pathin, some false)
  | 'p' :: 'ā' :: _ => some (.pathin, some true)
  | 'a' :: 'u' :: _ => some (.northern, none)
  | _ => none

private theorem has_front (stem front w : String) (g : Paradigm.Gender)
    (c : B063.Case) (count : Nat) (hb : Retroflex.base? stem = some front)
    (hw : w ∈ inflect [stem] g c count) : ∃ tail, w = front ++ tail := by
  cases hn : NumberCase.number? count with
  | none => simp [inflect, Paradigm.derive?, hb, hn] at hw
  | some n =>
    have mem : w ∈ Paradigm.forms front g c n := by
      simpa [inflect, Paradigm.derive?, hb, hn] using hw
    obtain ⟨tail, _, rfl⟩ := List.mem_map.mp mem
    exact ⟨tail, rfl⟩

-- connects: Panini.Batch.B099 | Panini.Grammar.Paradigm | recover_road | Any inflection in the sample identifies the base and, for pathin, the habituality choice.
theorem recover_road (b : Road) (c : B097.Vibhakti) (r : Reading) (g : Paradigm.Gender)
    (outCase : B063.Case) (count : Nat) (w : String)
    (hw : w ∈ inflect (roads b c r) g outCase count) :
    recover w = some (b, if b = .pathin then some (r == .goes true) else none) := by
  rw [roads_eq] at hw
  split at hw
  · let front := (expected b r).dropRight 1
    have hb : Retroflex.base? (expected b r) = some front := by
      cases r with
      | brought => cases b <;> decide
      | goes h => cases b <;> cases h <;> decide
    obtain ⟨s, rfl⟩ := has_front _ _ _ _ _ _ hb hw
    cases r with
    | brought => cases b <;> rfl
    | goes h => cases b <;> cases h <;> rfl
  · simp [inflect] at hw

theorem northern_ambiguity (c : B097.Vibhakti) (h : Bool) (g : Paradigm.Gender)
    (outCase : B063.Case) (count : Nat) (w : String) :
    w ∈ inflect (roads .northern c (.goes h)) g outCase count ↔
      w ∈ inflect (roads .northern c .brought) g outCase count := by
  simp [roads_eq, licensed, expected]

/-!
## A period measured in whole months

One cell per month, marked true if covered throughout. We test a proposed
reading of a single unbroken extent against the source case. Ending an
activity and obtaining its intended result are separate observations.
For 5.1.79 we restrict to cases of successful completion under 2.3.6.
This makes no general claim about other uses of the instrumental.
A count above one assumes an independently licensed numeral compound.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.5.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.6.htm
* https://sanskritvidya.com/panini/5/1/79
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.80.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.81.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.82.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.83.htm
* https://sanskritvidya.com/panini/5/1/84
-/

structure Extent where
  cells : List Bool
  ended : Bool
  attained : Bool
  deriving DecidableEq, Repr

def period (n : Nat) : B099.Period :=
  if NumberCase.number? n = some .sg then .simple .masa else .dvigu n .masa

def plans (e : Extent) (f : B099.Frame) : List B099.Plan :=
  (B024.measure .time (.extent e.cells e.ended e.attained)).flatMap fun c =>
    B099.derive (.time (period e.cells.length)) (restrictCase (fromRole c))
      (.temporal (.core .ordinary f))

def fits (e : Extent) (f : B099.Frame) : Bool :=
  !e.cells.isEmpty && e.cells.all id &&
    ((e.ended && e.attained) == decide (f = .accomplished))

-- coverage: 2.3.5 | plans_eq | A positive unbroken span without resultative completion supplies accusative for the four duration readings.
-- coverage: 2.3.6 | plans_eq | In an unbroken span, ending plus attainment supplies instrumental for successful completion.
-- coverage: 5.1.79 | plans_eq | The completion reading of a month expression survives only on the instrumental branch.
-- coverage: 5.1.80 | plans_eq | The duration readings survive only on the accusative branch, preserving age as an independent condition.
-- connects: Panini.Batch.B024 | Panini.Batch.B099 | plans_eq | Coverage and attainment compute the source case that admits or blocks the time derivative.
theorem plans_eq (e : Extent) (f : B099.Frame) :
    plans e f = if fits e f then B099.forms (period e.cells.length) f else [] := by
  obtain ⟨cs, ended, attained⟩ := e
  cases cs with
  | nil => simp [plans, fits, B024.measure, B024.guarded]
  | cons x xs =>
    cases f <;> cases ended <;> cases attained <;> cases h : (x :: xs).all id <;>
      simp only [plans, fits, B024.measure, B024.guarded, h, B099.forms] <;>
      simp [B099.derive, B099.Temporal.governs, B099.Frame.governs, restrictCase, fromRole]

theorem plans_iff (e : Extent) (f : B099.Frame) :
    plans e f ≠ [] ↔ e.cells ≠ [] ∧ (∀ b ∈ e.cells, b = true) ∧
      (f = .accomplished ↔ e.ended = true ∧ e.attained = true) := by
  rw [plans_eq]
  have nonempty : B099.forms (period e.cells.length) f ≠ [] :=
    (B099.core_case _ _ _ _).mpr rfl
  have exactFit : fits e f = true ↔ e.cells ≠ [] ∧ (∀ b ∈ e.cells, b = true) ∧
      (f = .accomplished ↔ e.ended = true ∧ e.attained = true) := by
    cases f <;> cases h : e.ended <;> simp [fits, h, and_assoc]
  rw [← exactFit]
  split <;> simp_all

-- connects: Panini.Integration.NumberCase | Panini.Batch.B099 | numerical_period | Only a single month uses the simple base. Six remains distinct from other plurals in the affix computation.
theorem numerical_period (n : Nat) :
    period n = (if n = 1 then .simple .masa else .dvigu n .masa) := by
  simp [period, (NumberCase.count_iff n).2.1]

/-- Spelling scope is one and six months, plus two and three for age.
At other counts plans remain available without a spelling claim. For
khañ the stem-final a has already been removed when attaching īna. -/
def spellMonth : Nat → B099.Plan → Option String
  | 1, .overt .thanj => some (B098.render (.word "māsa") .thanj)
  | 1, .overt .yat => some (B098.render (.word "māsa") .yat)
  | 1, .overt .khanj => some (B098.grade (B098.trimA "māsa") ++ "īna")
  | 2, .overt .yap => some ("dvi" ++ B098.trimA "māsa" ++ "ya")
  | 3, .overt .yap => some ("tri" ++ B098.trimA "māsa" ++ "ya")
  | 6, p => B099.sixStem p
  | _, _ => none

def months (e : Extent) (f : B099.Frame) :=
  (plans e f).filterMap (spellMonth e.cells.length)

def expectedMonths : Nat → Bool → List String
  | 1, true => ["māsya", "māsīna"]
  | 1, false => ["māsika"]
  | 2, true => ["dvimāsya"]
  | 3, true => ["trimāsya"]
  | 6, true => ["ṣaṇmāsya", "ṣāṇmāsya", "ṣāṇmāsika"]
  | 6, false => ["ṣaṇmāsika", "ṣāṇmāsya"]
  | _, _ => []

private theorem spellings (n : Nat) (f : B099.Frame) :
    (B099.forms (period n) f).filterMap (spellMonth n) = expectedMonths n f.age := by
  rw [numerical_period, B099.forms_eq]
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 =>
    cases ha : f.age <;> simp [B099.visibility, B099.choices, ha, B099.realize, B099.regular]
      <;> rfl

-- coverage: 5.1.81 | month_eq | Age at one month yields māsya and māsīna, with māsika outside age.
-- coverage: 5.1.82 | month_eq | Age in the two- and three-month dvigus uses yap and yields dvimāsya and trimāsya.
-- coverage: 5.1.83 | month_eq | The three six-month stems for age survive only in the compatible source reading.
-- coverage: 5.1.84 | month_eq | At six months outside age the options yield ṣaṇmāsika and ṣāṇmāsya.
-- connects: Panini.Batch.B098 | Panini.Batch.B099 | month_eq | Grade and spelling operations are selected by the period's affix plan.
theorem month_eq (e : Extent) (f : B099.Frame) :
    months e f = if fits e f then expectedMonths e.cells.length f.age else [] := by
  rw [months, plans_eq]
  split
  · exact spellings _ _
  · rfl

theorem six_shared (e : Extent) (h : e.cells.length = 6) (s : Bool) (stem : String) :
    (stem ∈ months e (B099.ageOf s) ∧ stem ∈ months e B099.illness) ↔
      fits e B099.illness ∧ stem = "ṣāṇmāsya" := by
  rw [month_eq, month_eq, h]
  have same : fits e (B099.ageOf s) = fits e B099.illness := rfl
  rw [same]
  cases hf : fits e B099.illness <;>
    simp [expectedMonths, B099.ageOf, B099.illness, B099.Frame.age]
  constructor
  · rintro ⟨rfl | rfl | rfl, h⟩ <;> simp_all
  · intro he
    simp [he]

-- connects: Panini.Batch.B099 | Panini.Grammar.Paradigm | month_inverse | Recover a licensed month stem and an outer case and number without conflating the month count and the referent count.
theorem month_inverse (e : Extent) (f : B099.Frame) (g : Paradigm.Gender)
    (outCase : B063.Case) (count : Nat) (w : String) :
    w ∈ inflect (months e f) g outCase count ↔
      fits e f ∧ ∃ s ∈ expectedMonths e.cells.length f.age,
        ∃ n, NumberCase.number? count = some n ∧ (outCase, n) ∈ Paradigm.analyze s g w := by
  rw [inflect_iff, month_eq]
  split <;> simp_all

/-- The seventh character is still in the uninflected part of each of
the four six-month stems. It distinguishes -ya from -ika independently
of the distinction between the two initial vowels. -/
private theorem six_front (s w : String) (age : Bool) (g : Paradigm.Gender)
    (c : B063.Case) (k : Nat) (hs : s ∈ expectedMonths 6 age)
    (hw : w ∈ inflect [s] g c k) : w.toList.take 7 = s.toList.take 7 := by
  have hb : Retroflex.base? s = some (s.dropRight 1) := by
    cases age <;> simp [expectedMonths] at hs
    · rcases hs with rfl | rfl <;> decide
    · rcases hs with rfl | rfl | rfl <;> decide
  obtain ⟨tail, rfl⟩ := has_front _ _ _ _ _ _ hb hw
  cases age <;> simp [expectedMonths] at hs
  · rcases hs with rfl | rfl <;> rfl
  · rcases hs with rfl | rfl | rfl <;> rfl

-- connects: Panini.Batch.B099 | Panini.Grammar.Paradigm | six_overlap | At every outer inflection, the age and illness readings share exactly the forms from ṣāṇmāsya.
theorem six_overlap (e : Extent) (h : e.cells.length = 6) (s : Bool)
    (g : Paradigm.Gender) (c : B063.Case) (k : Nat) (w : String) :
    (w ∈ inflect (months e (B099.ageOf s)) g c k ∧
     w ∈ inflect (months e B099.illness) g c k) ↔
      fits e B099.illness ∧ w ∈ inflect ["ṣāṇmāsya"] g c k := by
  rw [month_eq, month_eq, h]
  have same : fits e (B099.ageOf s) = fits e B099.illness := rfl
  rw [same]
  cases hf : fits e B099.illness with
  | false => simp [inflect]
  | true =>
    change (w ∈ inflect (expectedMonths 6 true) g c k ∧
      w ∈ inflect (expectedMonths 6 false) g c k) ↔
      true = true ∧ w ∈ inflect ["ṣāṇmāsya"] g c k
    constructor
    · rintro ⟨ha, hi⟩
      obtain ⟨a, hA, hwa⟩ := List.mem_flatMap.mp ha
      obtain ⟨b, hB, hwb⟩ := List.mem_flatMap.mp hi
      have wa : w ∈ inflect [a] g c k := by simpa [inflect] using hwa
      have wb : w ∈ inflect [b] g c k := by simpa [inflect] using hwb
      have eq := (six_front _ _ _ _ _ _ hA wa).symm.trans (six_front _ _ _ _ _ _ hB wb)
      have key : a = "ṣāṇmāsya" := by
        simp [expectedMonths] at hA hB
        rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl <;>
          revert eq <;> decide
      exact ⟨rfl, key ▸ wa⟩
    · rintro ⟨_, hw⟩
      simp [inflect, expectedMonths] at hw ⊢
      simp [hw]

/-! ## Boundary checks -/

example : inflect (traverse [] 1 4 true) .masc .nom 2 = ["pānthau"] ∧
    inflect (traverse [] 1 4 false) .masc .gen 1 = ["pathikasya"] ∧
    traverse [⟨⟨1, 4, .karman⟩, .ting⟩] 1 4 true = [] ∧
    traverse [⟨⟨2, 4, .karman⟩, .ting⟩] 1 4 true = ["pāntha"] ∧
    roads .pathin .dat (.goes true) = [] := by decide

example : inflect (roads .northern .ins .brought) .neuter .nom 1 = ["auttarapathikam"] ∧
    inflect (roads .northern .ins (.goes false)) .neuter .nom 1 = ["auttarapathikam"] ∧
    roads .northern .acc .brought = [] ∧
    inflect (roads .yojana .acc (.goes false)) .masc .nom 0 = [] := by decide

example : months ⟨[true], true, true⟩ .accomplished = ["māsika"] ∧
    months ⟨[true], true, false⟩ .accomplished = [] ∧
    months ⟨[true], true, false⟩ B099.illness = ["māsika"] ∧
    plans ⟨[true, false], false, false⟩ B099.illness = [] ∧
    plans ⟨[], false, false⟩ B099.illness = [] := by decide

example : let e : Extent := ⟨List.replicate 6 true, false, false⟩
    inflect (months e (B099.ageOf true)) .masc .nom 2 =
      ["ṣaṇmāsyau", "ṣāṇmāsyau", "ṣāṇmāsikau"] ∧
    inflect (months e B099.illness) .masc .nom 2 =
      ["ṣaṇmāsikau", "ṣāṇmāsyau"] ∧
    months e .accomplished = [] := by decide

end Panini.Derivation.Journey
