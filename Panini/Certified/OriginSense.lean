import Panini.RuleExact
import Panini.Batch.B080
import Panini.Batch.B081
import Panini.Batch.B082

/-!
# Śaiṣika selection and the meanings starting with birth

The Kāśikā at 4.3.1 ends the deśa heading. At 4.3.25 it expressly
distinguishes statements of meaning and supporting case (for suffixes
already prescribed) from statements prescribing particular suffixes.
Consequently this file has three kinds of questions.

* Which analysis can open a specified semantic domain for suffix choice?
* Which local affix proposals are available, including any co-prescribed
  change to the source and placement of an augment?
* With a suffix already introduced, does it remain or undergo luk?

These are steps. A default is tested **before** displacement by a more
specific prescription. A special offer displacing the default does not
include that default unless an option retains it. Other special rules
require separate decisions, e.g. naming at 4.3.28 after 4.3.24. Extra
vārttikas and downstream operations such as vṛddhi, it removal,
sup retention (6.3.17), accent and inflection are separate.

The lexical input is a prātipadika (also allowing the feminine suffixes),
or an indeclinable where appropriate, with an upstream sense analysis.
Stems use normalized IAST. Named words denote the particular lexemes
in the commentary. Homonymous words belonging to different lexemes
are distinguished upstream. The relation inventory also represents
the rest of the śaiṣika domain, with its own externally supplied
case requirement, and distinguishes senses outside that domain,
including the earlier descent and collectivity senses. Compare
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.92.htm
and the Kāśikā throughout
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
-/

namespace Panini.Certified.OriginSense
open Panini.Batch

inductive Vibhakti where
  | nom | acc | ins | dat | abl | gen | loc
  deriving DecidableEq

/-- A star time is time denoted by a nakṣatra, a season is an ṛtu.
The other indirect readings include the season of a characteristic
event, e.g. the appearance of a peacock's train. -/
inductive TimeKind where
  | nonTemporal | direct | associated | season | star
  deriving DecidableEq

inductive Frequency where
  | rare | frequent | nearlyAll | all
  deriving DecidableEq

inductive Speaker where
  | mrga | bird | human | other
  deriving DecidableEq

inductive Due where
  | debt | alms | other
  deriving DecidableEq

inductive Sense where
  | birth | made | obtained | bought | skilled
  | occurs (extent : Frequency)
  | possible | withinMeasure
  | suitable | flowering | ripening | sown
  | payable (what : Due)
  | utters (who : Speaker)
  | accustomed (possessorCase : Vibhakti)
  | remaining (required : Vibhakti)
  | outside
  deriving DecidableEq

inductive Heading where
  | born | work | prevalence | fits | seasonal | sowing | repayment | calling | practice
  | further (required : Vibhakti)
  deriving DecidableEq

inductive Denotation where
  | rite | devotee | illness | sunshine | fruit | parvan
  | silkCloth | worm | other
  deriving DecidableEq

/-- The nodes in the supporting analysis are grammatical occurrences.
Order is that of the canonical analysis, not arbitrary surface order.
Edges give semantic dependency. Time class, intended referent, naming
by the whole expression and register are independent analyses. -/
structure Frame where
  stem : String
  relation : Sense := .birth
  source : Nat := 1
  head : Nat := 2
  order : List Nat := [1,2]
  links : List (Nat × Nat) := [(1,2)]
  role : Vibhakti := .loc
  time : TimeKind := .nonTemporal
  target : Denotation := .other
  name : Bool := false
  style : B080.Register := .ordinary
  indecl : Bool := false

def connected (f : Frame) : Bool :=
  f.order.head? == some f.source && f.source != f.head &&
    f.order.contains f.head && f.links.contains (f.source, f.head)

def Supported (f : Frame) : Prop :=
  (∃ rest, f.order = f.source :: rest ∧ f.head ∈ rest) ∧
    f.source ≠ f.head ∧ (f.source,f.head) ∈ f.links

theorem connected_iff (f : Frame) : connected f = true ↔ Supported f := by
  cases e : f.order with
  | nil => simp [connected, Supported, e]
  | cons x xs =>
    by_cases h : f.source = f.head
    · simp [connected, Supported, e, h]
    · simp [connected, Supported, e, h, Ne.symm h, and_assoc, and_left_comm, and_comm]
      exact fun hx _ hhead => (h (hhead.trans hx).symm).elim

def temporal (f : Frame) := f.time != .nonTemporal

def Temporal (f : Frame) : Prop :=
  f.time = .direct ∨ f.time = .associated ∨ f.time = .season ∨ f.time = .star

theorem temporal_iff (f : Frame) : temporal f = true ↔ Temporal f := by
  cases h : f.time <;> simp [temporal, Temporal, h]

def classify : Sense → Option Heading
  | .birth => some .born
  | .made | .obtained | .bought | .skilled => some .work
  | .occurs .nearlyAll => some .prevalence
  | .possible | .withinMeasure => some .fits
  | .suitable | .flowering | .ripening => some .seasonal
  | .sown => some .sowing
  | .payable .debt => some .repayment
  | .utters .mrga => some .calling
  | .accustomed .gen => some .practice
  | .remaining c => some (.further c)
  | _ => none

def environment (h : Heading) (f : Frame) : Bool :=
  match h with
  | .further c => f.role == c
  | .practice => temporal f && f.role == .nom
  | .born | .work | .prevalence | .fits => f.role == .loc
  | _ => temporal f && f.role == .loc

def dispatch (f : Frame) : Option Heading := do
  if !connected f then none else
    let h ← classify f.relation
    if environment h f then some h else none

theorem dispatched (f : Frame) (h : Heading) :
    dispatch f = some h ↔
      Supported f ∧ classify f.relation = some h ∧ environment h f = true := by
  simp only [dispatch, ← connected_iff]
  cases connected f <;> cases classify f.relation <;> simp
  constructor
  · rintro ⟨p,rfl⟩; exact ⟨rfl,p⟩
  · rintro ⟨rfl,p⟩; exact ⟨p,rfl⟩

/-- The semantic step delivers its particular heading to the
yathāvihita suffix selection. The source object remains in the frame. -/
def openFor (h : Heading) (f : Frame) := dispatch f == some h

def Local (f : Frame) := Supported f ∧ f.role = .loc

def Born (f : Frame) := Local f ∧ f.relation = .birth

theorem born_iff (f : Frame) : openFor .born f = true ↔ Born f := by
  simp only [openFor, beq_iff_eq, dispatched, environment, Born, Local]
  cases e : f.relation <;> simp [classify, and_assoc, and_left_comm, and_comm]
  all_goals split <;> simp_all [Heading.noConfusion]

-- coverage: 4.3.25 | exactBirth | Authorize inherited affix selection for birth at a semantically connected locative source of any lexical class.
-- reading: 4.3.25 | exactBirth | Kāśikā on tatra and jāta as case and sense instructions for the previously prescribed suffixes, ending the time restriction. | Analyzed nominal occurrences, dependency, case and intended meaning. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactBirth : RuleExact "4.3.25" (openFor .born) Born := by
  exact ⟨born_iff, ⟨{stem := "mathurā"}, rfl⟩, ⟨{stem := "mathurā", role := .abl}, rfl⟩⟩


/-- By sense, without reference to the executable classification.
For prāyabhava the extent is just short of totality, qualitatively
distinguished from both bare frequency and universality. -/
def Expresses (s : Sense) : Heading → Prop
  | .born => s = .birth
  | .work => s = .made ∨ s = .obtained ∨ s = .bought ∨ s = .skilled
  | .prevalence => s = .occurs .nearlyAll
  | .fits => s = .possible ∨ s = .withinMeasure
  | .seasonal => s = .suitable ∨ s = .flowering ∨ s = .ripening
  | .sowing => s = .sown
  | .repayment => s = .payable .debt
  | .calling => s = .utters .mrga
  | .practice => s = .accustomed .gen
  | .further c => s = .remaining c

theorem classifies (s : Sense) (h : Heading) :
    classify s = some h ↔ Expresses s h := by
  cases s <;> cases h <;> simp [classify, Expresses]
  all_goals split <;> simp_all

theorem opens (h : Heading) (f : Frame) : openFor h f = true ↔
    Supported f ∧ Expresses f.relation h ∧ environment h f = true := by
  rw [openFor, beq_iff_eq, dispatched, classifies]

def workSense (f : Frame) : Prop :=
  Local f ∧ (f.relation = .made ∨ f.relation = .obtained ∨
    f.relation = .bought ∨ f.relation = .skilled)

-- coverage: 4.3.38 | exactWork | The same locative source can support making, obtaining, buying or skill, each distinct from birth.
-- reading: 4.3.38 | exactWork | Kāśikā distinguishes the four verbal meanings even when their real-world extensions overlap. | Intended lexical relation, case, analysis order and dependency. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactWork : RuleExact "4.3.38" (openFor .work) workSense := by
  constructor
  · intro f; simp [opens, Expresses, environment, workSense, Local, and_assoc, and_left_comm, and_comm]
  · exact ⟨{stem := "srughna", relation := .bought}, rfl⟩
  · exact ⟨{stem := "srughna", relation := .birth}, rfl⟩

def Prevalence (f : Frame) : Prop := Local f ∧ f.relation = .occurs .nearlyAll

-- coverage: 4.3.39 | exactUsual | Locative construction for predominant occurrence just short of universality.
-- reading: 4.3.39 | exactUsual | Kāśikā on prāya as a small shortfall from totality within the distinct prāyabhava heading. | Qualitative extent of occurrence, with no numerical cutoff, and supporting case analysis. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactUsual : RuleExact "4.3.39" (openFor .prevalence) Prevalence := by
  constructor
  · intro f; simp [opens, Expresses, environment, Prevalence, Local, and_assoc, and_left_comm, and_comm]
  · exact ⟨{stem := "srughna", relation := .occurs .nearlyAll}, rfl⟩
  · exact ⟨{stem := "srughna", relation := .occurs .all}, rfl⟩

def Fits (f : Frame) : Prop := Local f ∧ (f.relation = .possible ∨ f.relation = .withinMeasure)

-- coverage: 4.3.41 | exactPossible | Locative saṃbhūta covers possibility and fitting without excess, excluding birth and simple occurrence.
-- reading: 4.3.41 | exactPossible | Kāśikā's avakḷpti and pramāṇānatireka interpretation. | Semantic distinction from existence and origin, supporting case and analysis. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactPossible : RuleExact "4.3.41" (openFor .fits) Fits := by
  constructor
  · intro f; simp [opens, Expresses, environment, Fits, Local, and_assoc, and_left_comm, and_comm]
  · exact ⟨{stem := "mathurā", relation := .withinMeasure}, rfl⟩
  · exact ⟨{stem := "mathurā", relation := .birth}, rfl⟩

def Dated (f : Frame) := Local f ∧ Temporal f

def seasonalSense (f : Frame) : Prop :=
  Dated f ∧ (f.relation = .suitable ∨ f.relation = .flowering ∨ f.relation = .ripening)

-- coverage: 4.3.43 | exactSeasonal | Suitability, flowering and ripening take a time-denoting locative of any temporal kind.
-- reading: 4.3.43 | exactSeasonal | Kāśikā brings in kāla alongside continued tatra, all three senses use inherited affixes. | Analyzed relation, time denotation, case, order and dependency. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactSeasonal : RuleExact "4.3.43" (openFor .seasonal) seasonalSense := by
  constructor
  · intro f
    simp [opens, Expresses, environment, temporal_iff, seasonalSense, Dated, Local,
      and_assoc, and_left_comm, and_comm]
  · exact ⟨{stem := "vasanta", time := .season, relation := .flowering}, rfl⟩
  · exact ⟨{stem := "mathurā", relation := .flowering}, rfl⟩

def Sowing (f : Frame) : Prop := Dated f ∧ f.relation = .sown

-- coverage: 4.3.44 | exactSowing | Authorize the sown reading with locative time, in its own domain for the following exceptions.
-- reading: 4.3.44 | exactSowing | Kāśikā continues both tatra and kāla and keeps sowing separate from ripening. | Relation, time denotation, supporting case and dependencies. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactSowing : RuleExact "4.3.44" (openFor .sowing) Sowing := by
  constructor
  · intro f
    simp [opens, Expresses, environment, temporal_iff, Sowing, Dated, Local,
      and_assoc, and_left_comm, and_comm]
  · exact ⟨{stem := "grīṣma", time := .season, relation := .sown}, rfl⟩
  · exact ⟨{stem := "grīṣma", time := .season, relation := .ripening}, rfl⟩

def Repayment (f : Frame) : Prop := Dated f ∧ f.relation = .payable .debt

-- coverage: 4.3.47 | exactRepayment | The due-date reading requires a debt payable at the indicated locative time and excludes alms.
-- reading: 4.3.47 | exactRepayment | Kāśikā takes ṛṇa to describe the very thing payable, continuing tatra and kāla. | Nature of the payment, time denotation and supporting case analysis. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactRepayment : RuleExact "4.3.47" (openFor .repayment) Repayment := by
  constructor
  · intro f
    simp [opens, Expresses, environment, temporal_iff, Repayment, Dated, Local,
      and_assoc, and_left_comm, and_comm]
  · exact ⟨{stem := "māsa", time := .direct, relation := .payable .debt}, rfl⟩
  · exact ⟨{stem := "māsa", time := .direct, relation := .payable .alms}, rfl⟩

def callingSense (f : Frame) : Prop := Dated f ∧ f.relation = .utters .mrga

-- coverage: 4.3.51 | exactCall | A mṛga calling at the indicated locative time qualifies, excluding a bird such as the owl.
-- reading: 4.3.51 | exactCall | Kāśikā retains time and locative, restricting the subject of utterance to mṛga. | Speaker class from lexical semantics, relation, time and supporting analysis. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactCall : RuleExact "4.3.51" (openFor .calling) callingSense := by
  constructor
  · intro f
    simp [opens, Expresses, environment, temporal_iff, callingSense, Dated, Local,
      and_assoc, and_left_comm, and_comm]
  · exact ⟨{stem := "niśā", time := .direct, relation := .utters .mrga}, rfl⟩
  · exact ⟨{stem := "niśā", time := .direct, relation := .utters .bird}, rfl⟩

def practiceSense (f : Frame) : Prop :=
  Supported f ∧ Temporal f ∧ f.role = .nom ∧ f.relation = .accustomed .gen

-- coverage: 4.3.52 | exactHabit | Switch to nominative time and a genitive possessor for the time or associated activity that person has mastered.
-- reading: 4.3.52 | exactHabit | Kāśikā takes soḍha as mastered or practiced, including time by association with study. | Role of each occurrence, intended habituation, time denotation and semantic dependency. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactHabit : RuleExact "4.3.52" (openFor .practice) practiceSense := by
  constructor
  · intro f
    simp [opens, Expresses, environment, temporal_iff, practiceSense, and_assoc,
      and_left_comm, and_comm]
  · exact ⟨{stem := "niśā", time := .associated, role := .nom, relation := .accustomed .gen}, rfl⟩
  · exact ⟨{stem := "niśā", time := .associated, role := .loc, relation := .accustomed .gen}, rfl⟩


/-! ## Affix selection

A general prescription accepts any supported use in the śaiṣika
domain, including the other senses beyond 4.3.52. A more restrictive
one reuses the corresponding semantic decision above. -/

def active (f : Frame) := (dispatch f).isSome

def Residual (f : Frame) : Prop :=
  Supported f ∧ ∃ h, Expresses f.relation h ∧ environment h f = true

theorem active_iff (f : Frame) : active f = true ↔ Residual f := by
  simp only [active, Option.isSome_iff_exists, dispatched, classifies, Residual]
  constructor
  · rintro ⟨h,p,r⟩
    exact ⟨p,h,r⟩
  · rintro ⟨p,h,r⟩
    exact ⟨h,p,r⟩

inductive Mark where
  | «aṇ» | «añ» | «khañ» | cha | yat | ma | plainA | «yañ»
  | «ṭhañ» | «ṭhak» | «ṭhap» | «eṇya» | tyap | «ṭyu» | «ṭyul»
  | «vuñ» | vun | kan | «ḍhañ» | other (id : Nat)
  deriving DecidableEq

/-- The optional nonderivation of 4.1.82 keeps the original analysis.
A positive operation names the actual source, the resulting base,
and the augment material at the front of the marked suffix. -/
inductive Action where
  | defer (order : List Nat)
  | attach (source : Nat) (base : String) (front : List Char) (affix : Mark)
  deriving DecidableEq

structure Ask where
  input : Frame
  answer : Action

def plain (f : Frame) (a : Mark) : Action := .attach f.source f.stem [] a
def augmented (f : Frame) (a : Mark) : Action := .attach f.source f.stem ['t'] a

def award (q : Ask) (ok : Bool) (xs : List Action) : Bool :=
  ok && (.defer q.input.order :: xs).contains q.answer

def give (q : Ask) (ok : Bool) (marks : List Mark) : Bool :=
  award q ok (marks.map (plain q.input))

def Retain (q : Ask) : Prop := q.answer = .defer q.input.order

def Offer (q : Ask) (a : Mark) : Prop := Retain q ∨ q.answer = plain q.input a

def Pair (q : Ask) (a b : Mark) : Prop :=
  Retain q ∨ q.answer = plain q.input a ∨ q.answer = plain q.input b

theorem awarded (q : Ask) (ok : Bool) (xs : List Action) :
    award q ok xs = true ↔ ok = true ∧ (Retain q ∨ q.answer ∈ xs) := by
  simp [award, Retain]

theorem single (q : Ask) (ok : Bool) (a : Mark) :
    give q ok [a] = true ↔ ok = true ∧ Offer q a := by
  simp [give, awarded, Offer]

theorem double (q : Ask) (ok : Bool) (a b : Mark) :
    give q ok [a,b] = true ↔ ok = true ∧ Pair q a b := by
  simp [give, awarded, Pair]

private def useMark (f : Frame) (a : Mark) : Ask := ⟨f, plain f a⟩

/-! ### Birth-specific suffixes

Saṃjñā is read through 4.3.28. The Kāśikā reports a competing
continuation to 4.3.38, but explains 4.3.29 onward without the
name qualification. We do not conflate vun and vuñ, nor ṭhap,
ṭhañ and ṭhak, despite similar segmental realizations. -/

def rainBirth (q : Ask) : Bool :=
  give q (openFor .born q.input && q.input.stem == "prāvṛṣ") [.«ṭhap»]

def birthInRains (q : Ask) : Prop :=
  Born q.input ∧ q.input.stem = "prāvṛṣ" ∧ Offer q .«ṭhap»

-- coverage: 4.3.26 | exactRainBirth | For birth at prāvṛṣ, ṭhap replaces the seasonal eṇya offer.
-- reading: 4.3.26 | exactRainBirth | Kāśikā carries locative birth from 4.3.25 and distinguishes the p marker for accent. | Prāvṛṣ in its conventional rainy-season sense, case and semantic analysis. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactRainBirth : RuleExact "4.3.26" rainBirth birthInRains := by
  constructor
  · intro q; simp [rainBirth, single, born_iff, birthInRains, and_assoc]
  · exact ⟨useMark {stem := "prāvṛṣ", time := .season} .«ṭhap», rfl⟩
  · exact ⟨useMark {stem := "prāvṛṣ", time := .season} .«eṇya», rfl⟩

def bornName (q : Ask) (bases : List String) (a : Mark) :=
  give q (openFor .born q.input && q.input.name && bases.contains q.input.stem) [a]

def autumnName (q : Ask) := bornName q ["śarad"] .«vuñ»

def autumnReading (q : Ask) : Prop :=
  Born q.input ∧ q.input.name = true ∧ q.input.stem = "śarad" ∧ Offer q .«vuñ»

-- coverage: 4.3.27 | exactAutumnName | Locative śarad takes vuñ in birth when the derivative as a whole is a conventional name.
-- reading: 4.3.27 | exactAutumnName | Kāśikā's saṃjñā of the whole expression, displacing seasonal aṇ only for this designation. | Autumn lexeme, naming status, birth relation and supporting case analysis. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactAutumnName : RuleExact "4.3.27" autumnName autumnReading := by
  constructor
  · intro q; simp [autumnName, bornName, single, born_iff, autumnReading, and_assoc]
  · exact ⟨useMark {stem := "śarad", time := .season, name := true} .«vuñ», rfl⟩
  · exact ⟨useMark {stem := "śarad", time := .season} .«vuñ», rfl⟩

def sixNames (q : Ask) := bornName q B081.nameBases .vun

def sixReading (q : Ask) : Prop :=
  Born q.input ∧ q.input.name = true ∧
    (q.input.stem = "pūrvāhṇa" ∨ q.input.stem = "aparāhṇa" ∨
     q.input.stem = "ārdrā" ∨ q.input.stem = "mūla" ∨
     q.input.stem = "pradoṣa" ∨ q.input.stem = "avaskara") ∧ Offer q .vun

-- coverage: 4.3.28 | exactSixNames | Only the six listed bases take this vun under the locative birth and naming conditions.
-- reading: 4.3.28 | exactSixNames | Kāśikā continues saṃjñā through avaskara, displacing the prior offers from the day parts, star times, dusk and the ordinary base. | Lexemes in their intended senses, naming by the whole, supporting analysis. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactSixNames : RuleExact "4.3.28" sixNames sixReading := by
  constructor
  · intro q; simp [sixNames, bornName, B081.nameBases, single, born_iff, sixReading, and_assoc]
  · exact ⟨useMark {stem := "mūla", time := .star, name := true} .vun, rfl⟩
  · exact ⟨useMark {stem := "avaskara", name := false} .vun, rfl⟩

def road (q : Ask) : Bool :=
  award q (openFor .born q.input && q.input.stem == "pathi")
    [.attach q.input.source "pantha" [] .vun]

def roadReading (q : Ask) : Prop :=
  Born q.input ∧ q.input.stem = "pathi" ∧
    (Retain q ∨ q.answer = .attach q.input.source "pantha" [] .vun)

-- coverage: 4.3.29 | exactRoad | Locative birth from pathi simultaneously substitutes pantha and attaches vun.
-- reading: 4.3.29 | exactRoad | Kāśikā on the coupled substitution, following the reading without further saṃjñā restriction. | The path lexeme is keyed as pathi per the commentary and B081, with its own locative analysis. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactRoad : RuleExact "4.3.29" road roadReading := by
  constructor
  · intro q; simp [road, awarded, born_iff, roadReading, and_assoc]
  · exact ⟨⟨{stem := "pathi"}, .attach 1 "pantha" [] .vun⟩, rfl⟩
  · exact ⟨useMark {stem := "pathi"} .vun, rfl⟩

def moonForms := ["amāvāsyā","amāvasyā"]

def moon (third : Bool) (q : Ask) :=
  let prior : List Mark := [.vun,.«aṇ»]
  give q (openFor .born q.input && moonForms.contains q.input.stem)
    (if third then .plainA :: prior else prior)

def MoonSource (f : Frame) : Prop :=
  Born f ∧ (f.stem = "amāvāsyā" ∨ f.stem = "amāvasyā")

def secondMoon (q : Ask) : Prop := MoonSource q.input ∧ Pair q .vun .«aṇ»

def thirdMoon (q : Ask) : Prop :=
  secondMoon q ∨ (MoonSource q.input ∧ q.answer = plain q.input .plainA)

-- coverage: 4.3.30 | exactMoonOption | Birth at either spelling of new moon offers vun and keeps the inherited aṇ.
-- reading: 4.3.30 | exactMoonOption | Kāśikā on vā, before 4.3.31, and the identity of the long and shortened variants. | Analyzed new-moon lexeme, case and birth construction. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactMoonOption : RuleExact "4.3.30" (moon false) secondMoon := by
  constructor
  · intro q; simp [moon, moonForms, double, born_iff, secondMoon, MoonSource]
  · exact ⟨useMark {stem := "amāvasyā", time := .direct} .«aṇ», rfl⟩
  · exact ⟨useMark {stem := "amāvāsyā", time := .direct} .plainA, rfl⟩

-- coverage: 4.3.31 | exactThirdMoon | Add plain a to both earlier offers for each new-moon spelling without displacing either.
-- reading: 4.3.31 | exactThirdMoon | Kāśikā interprets ca as adding a third affix to vun and aṇ for both variants. | New-moon lexeme, supporting locative birth construction. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactThirdMoon : RuleExact "4.3.31" (moon true) thirdMoon := by
  constructor
  · intro q
    simp [moon, moonForms, give, awarded, born_iff, thirdMoon, secondMoon, MoonSource,
      Pair, ← and_or_left, or_assoc, or_left_comm, or_comm]
  · exact ⟨useMark {stem := "amāvāsyā", time := .direct} .plainA, rfl⟩
  · exact ⟨useMark {stem := "amāvasyā", time := .direct} .«añ», rfl⟩


def riverStage (extra : Bool) (q : Ask) : Bool :=
  let s := q.input.stem
  let inherited : List Mark := [.kan]
  let added := if s == "sindhu" then Mark.«aṇ» else .«añ»
  give q (openFor .born q.input && ["sindhu","apakara"].contains s)
    (if extra then added :: inherited else inherited)

def kanReading (q : Ask) : Prop :=
  Born q.input ∧ (q.input.stem = "sindhu" ∨ q.input.stem = "apakara") ∧ Offer q .kan

def parallelReading (q : Ask) : Prop :=
  Born q.input ∧
    ((q.input.stem = "sindhu" ∧ Pair q .«aṇ» .kan) ∨
     (q.input.stem = "apakara" ∧ Pair q .«añ» .kan))

-- coverage: 4.3.32 | exactKan | Birth from sindhu and apakara selects kan before the ordered additions, even for a person.
-- reading: 4.3.32 | exactKan | Kāśikā displaces earlier aṇ and human vuñ at this step. | The two lexemes and the supporting locative birth analysis, without a name requirement. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactKan : RuleExact "4.3.32" (riverStage false) kanReading := by
  constructor
  · intro q; simp [riverStage, single, born_iff, kanReading, and_assoc]
  · exact ⟨useMark {stem := "sindhu"} .kan, rfl⟩
  · exact ⟨useMark {stem := "sindhu"} .«vuñ», rfl⟩

-- coverage: 4.3.33 | exactOrdered | Retain kan while adding aṇ only to sindhu and añ only to apakara, preserving marked identity.
-- reading: 4.3.33 | exactOrdered | Kāśikā pairs bases and extra suffixes in order and continues kan. | Normalized lexeme and locative birth analysis without a name requirement. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactOrdered : RuleExact "4.3.33" (riverStage true) parallelReading := by
  constructor
  · intro q
    by_cases h : q.input.stem = "sindhu"
    · simp [riverStage, double, born_iff, parallelReading, h]
    · simp [riverStage, double, born_iff, parallelReading, h, and_assoc]
  · exact ⟨useMark {stem := "apakara"} .«añ», rfl⟩
  · exact ⟨useMark {stem := "apakara"} .«aṇ», rfl⟩

/-!
### Deletion at the suffix slot

The caller supplies the actual birth suffix **already introduced**
on the base, before realization. The question concerns its entire
visibility, independent of its mark. Loss of any feminine suffix by
1.2.49 is a distinct consequence. The star class records time denoted
by the nakṣatra (cf. Nyāsa on the prior 4.2.3 and 4.2.4 steps).

We use Kaiyaṭa and Haradatta's short svāti, extending to its feminine
derivative svātī by the liṅgaviśiṣṭa convention. Likewise śāla and
śālā in the shelter compounds (see 2.4.25). Compare Tattvabodhinī at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.34.htm
and Nyāsa and Tattvabodhinī at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.36.htm .
This does not extrapolate a fixed two-way option to the bahulam of
4.3.37 or add the separate vārttika prescriptions at 4.3.34.
-/
structure Loss where
  input : Frame
  prior : Mark
  visible : Option Mark
  /-- Present only for an actual multi-member analysis. -/
  lastMember : Option String := none

def erase (q : Loss) (applies optional : Bool) : Bool :=
  let outputs := if optional then [none, some q.prior] else [none]
  openFor .born q.input && applies && outputs.contains q.visible

theorem erase_iff (q : Loss) (b t : Bool) : erase q b t = true ↔
    Born q.input ∧ b = true ∧ (q.visible = none ∨ t = true ∧ q.visible = some q.prior) := by
  cases t <;> simp [erase, born_iff, and_assoc]

def starLoss (q : Loss) :=
  erase q (q.input.time == .star && ("svātī" :: B081.stars).contains q.input.stem) false

def starReading (q : Loss) : Prop :=
  Born q.input ∧ q.input.time = .star ∧
    (q.input.stem = "śraviṣṭhā" ∨ q.input.stem = "phalgunī" ∨
     q.input.stem = "anurādhā" ∨ q.input.stem = "svāti" ∨ q.input.stem = "svātī" ∨
     q.input.stem = "tiṣya" ∨ q.input.stem = "punarvasu" ∨ q.input.stem = "hasta" ∨
     q.input.stem = "viśākhā" ∨ q.input.stem = "aṣāḍhā" ∨ q.input.stem = "bahulā") ∧
    q.visible = none

-- coverage: 4.3.34 | exactStars | Mandatory loss of the birth suffix at the ten named nakṣatra times, allowing the gender variant of svāti.
-- reading: 4.3.34 | exactStars | Kāśikā on the ten lexemes and Nyāsa on their time use, with the short svāti reading extended as in Tattvabodhinī. | The previously introduced suffix, star-time classification, lexeme and locative birth analysis. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactStars : RuleExact "4.3.34" starLoss starReading := by
  constructor
  · intro q
    simp [starLoss, erase_iff, B081.stars, starReading, and_assoc, or_assoc, or_left_comm, or_comm]
  · exact ⟨{input := {stem := "svātī", time := .star}, prior := .«aṇ», visible := none}, rfl⟩
  · exact ⟨{input := {stem := "hasta"}, prior := .«aṇ», visible := none}, rfl⟩

def shelterLoss (q : Loss) :=
  erase q (q.lastMember == some "sthāna" ||
    ["gośāla","gośālā","kharaśāla","kharaśālā"].contains q.input.stem) false

def shelterReading (q : Loss) : Prop :=
  Born q.input ∧ (q.lastMember = some "sthāna" ∨ q.input.stem = "gośāla" ∨
    q.input.stem = "gośālā" ∨ q.input.stem = "kharaśāla" ∨ q.input.stem = "kharaśālā") ∧
    q.visible = none

-- coverage: 4.3.35 | exactShelters | Mandatory birth-suffix loss for compounds ending in the member sthāna and the two named shelters.
-- reading: 4.3.35 | exactShelters | Kāśikā reads sthānānta and the cow and donkey shelters, taking the gender variants together as at 4.3.36. | Final member from morphological segmentation, birth construction, lexeme and prior suffix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactShelters : RuleExact "4.3.35" shelterLoss shelterReading := by
  constructor
  · intro q; simp [shelterLoss, erase_iff, shelterReading]
  · exact ⟨{input := {stem := "gosthāna"}, lastMember := some "sthāna",
             prior := .«aṇ», visible := none}, rfl⟩
  · exact ⟨{input := {stem := "sthāna"}, prior := .«aṇ», visible := none}, rfl⟩

def calfLoss (q : Loss) :=
  erase q (["vatsaśāla","vatsaśālā"].contains q.input.stem ||
    q.input.time == .star && ["abhijit","aśvayuj","śatabhiṣaj"].contains q.input.stem) true

def calfReading (q : Loss) : Prop :=
  Born q.input ∧
    (q.input.stem = "vatsaśāla" ∨ q.input.stem = "vatsaśālā" ∨
     (q.input.time = .star ∧ (q.input.stem = "abhijit" ∨ q.input.stem = "aśvayuj" ∨
       q.input.stem = "śatabhiṣaj"))) ∧
    (q.visible = none ∨ q.visible = some q.prior)

-- coverage: 4.3.36 | exactCalf | The calf shelter and three star times offer both full loss and preservation of precisely the incoming birth suffix.
-- reading: 4.3.36 | exactCalf | Kāśikā on optional luk and Nyāsa on both the neuter and feminine forms of the shelter lexeme. | Suffix already selected, supporting birth analysis, lexical and star-time distinctions. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactCalf : RuleExact "4.3.36" calfLoss calfReading := by
  constructor
  · intro q; simp [calfLoss, erase_iff, calfReading, or_assoc]
  · exact ⟨{input := {stem := "vatsaśālā"}, prior := .«aṇ», visible := some .«aṇ»}, rfl⟩
  · exact ⟨{input := {stem := "abhijit", time := .star},
             prior := .«aṇ», visible := some .«añ»}, rfl⟩


/-! ### Exceptions under the later meanings -/

def bodyRegion (q : Ask) :=
  give q (openFor .prevalence q.input &&
    ["upajānu", "upakarṇa", "upanīvi"].contains q.input.stem) [.«ṭhak»]

def regionReading (q : Ask) : Prop :=
  Prevalence q.input ∧
    (q.input.stem = "upajānu" ∨ q.input.stem = "upakarṇa" ∨ q.input.stem = "upanīvi") ∧
    Offer q .«ṭhak»

-- coverage: 4.3.40 | exactRegion | Three named locative bases select ṭhak for predominant occurrence.
-- reading: 4.3.40 | exactRegion | Kāśikā construes the prescription as an exception to aṇ only under prāyabhava. | Normalized stem, degree of occurrence and supporting analysis. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactRegion : RuleExact "4.3.40" bodyRegion regionReading := by
  constructor
  · intro q
    simp [bodyRegion, single, exactUsual.iff_spec, regionReading, and_assoc]
  · exact ⟨useMark {stem := "upajānu", relation := .occurs .nearlyAll} .«ṭhak», rfl⟩
  · exact ⟨useMark {stem := "upajānu", relation := .made} .«ṭhak», rfl⟩

/-!
Nyāsa explains that kauśeya denotes a product of the silkworm's
cocoon. We follow Tattvabodhinī's satkāryavāda explanation of how
that conventional sense falls under saṃbhūta here. The cloth is
understood as potentially present in its material cause. The other
4.3.41 reading, fitting within a given measure, cannot license this
special suffix. The alternative placement under the vikāra section
is a distinct analysis. See
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.42.htm .
-/
inductive Container where
  | cocoon | sheath | other
  deriving DecidableEq

/-- The pairs identify material and product occurrences in the
intended meaning, independently of any grammatical derivation. -/
structure MaterialUse extends Ask where
  container : Container
  products : List (Nat × Nat)

def silk (q : MaterialUse) :=
  let f := q.input
  give q.toAsk (openFor .fits f && f.relation == .possible &&
    f.stem == "kośa" && q.container == .cocoon && f.target == .silkCloth &&
    q.products.contains (f.source, f.head)) [.«ḍhañ»]

def clothReading (q : MaterialUse) : Prop :=
  Local q.input ∧ q.input.relation = .possible ∧ q.input.stem = "kośa" ∧
    q.container = .cocoon ∧ q.input.target = .silkCloth ∧
    (q.input.source, q.input.head) ∈ q.products ∧ Offer q.toAsk .«ḍhañ»

private def cloth (s : Sense) : MaterialUse :=
  ⟨useMark {stem := "kośa", target := .silkCloth, relation := s} .«ḍhañ»,
    .cocoon, [(1,2)]⟩

-- coverage: 4.3.42 | exactSilk | Give ḍhañ for silk cloth understood as potentially present in its source cocoon, excluding mere fit, the worm and the sword sheath.
-- reading: 4.3.42 | exactSilk | Kāśikā's conventional use with Nyāsa on the cocoon product and Tattvabodhinī on potential existence in the material cause. | Container sense of kośa, material and product occurrences, cloth referent, locative and intended relation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactSilk : RuleExact "4.3.42" silk clothReading := by
  constructor
  · intro q
    by_cases h : q.input.relation = .possible <;>
      simp [silk, single, exactPossible.iff_spec, Fits, clothReading, h, and_assoc]
  · exact ⟨cloth .possible, rfl⟩
  · exact ⟨cloth .withinMeasure, rfl⟩

theorem mereFit (q : MaterialUse) (h : q.input.relation = .withinMeasure) :
    silk q = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have incompatible := ((exactSilk.iff_spec q).mp yes).2.1
  simp [h] at incompatible

theorem clothContrasts :
    openFor .fits (cloth .withinMeasure).input = true ∧
    silk {cloth .withinMeasure with products := []} = false ∧
    silk {cloth .possible with products := [(3,2)]} = false ∧
    silk {cloth .possible with container := .sheath} = false ∧
    silk {cloth .possible with input.target := .worm} = false ∧
    silk (cloth .possible) = true := by decide

def fullMoon (q : Ask) :=
  give q (openFor .sowing q.input && q.input.stem == "āśvayujī") [.«vuñ»]

def ashvayuja (q : Ask) : Prop :=
  Sowing q.input ∧ q.input.stem = "āśvayujī" ∧ Offer q .«vuñ»

private def seeds (s : String) (t : TimeKind := .season) : Frame :=
  {stem := s, time := t, relation := .sown}

-- coverage: 4.3.45 | exactFullMoon | Sowing at the full moon āśvayujī selects vuñ in place of ordinary time ṭhañ.
-- reading: 4.3.45 | exactFullMoon | Kāśikā distinguishes the full moon associated with the Aśvinīs and continues the locative sown sense. | Full-moon lexeme, time status, sowing sense and supporting analysis. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactFullMoon : RuleExact "4.3.45" fullMoon ashvayuja := by
  constructor
  · intro q; simp [fullMoon, single, exactSowing.iff_spec, ashvayuja, and_assoc]
  · exact ⟨useMark (seeds "āśvayujī" .direct) .«vuñ», rfl⟩
  · exact ⟨useMark (seeds "āśvayujī" .direct) .«ṭhañ», rfl⟩

/-- The optional exception either replaces the incoming affix by vuñ
or leaves that very affix intact. The caller supplies what would
otherwise obtain, normally seasonal aṇ, without fixing a precedence
between the spring rule of 4.3.20 and 4.3.16 in the input. -/
structure SownChoice extends Ask where
  previous : Mark

def seasonSeed (q : SownChoice) :=
  give q.toAsk (openFor .sowing q.input && ["grīṣma","vasanta"].contains q.input.stem)
    [.«vuñ», q.previous]

def optionalSeed (q : SownChoice) : Prop :=
  Sowing q.input ∧ (q.input.stem = "grīṣma" ∨ q.input.stem = "vasanta") ∧
    (Retain q.toAsk ∨ q.answer = plain q.input .«vuñ» ∨ q.answer = plain q.input q.previous)

-- coverage: 4.3.46 | exactSeasonSeed | For sowing in summer or spring offer vuñ or retain the inherited marked suffix.
-- reading: 4.3.46 | exactSeasonSeed | Kāśikā continues vuñ optionally, normally against seasonal aṇ, in the locative sowing sense alone. | Analyzed time lexeme, semantic support and otherwise assigned suffix before this optional override. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactSeasonSeed : RuleExact "4.3.46" seasonSeed optionalSeed := by
  constructor
  · intro q; simp [seasonSeed, double, Pair, exactSowing.iff_spec, optionalSeed, and_assoc]
  · exact ⟨⟨useMark (seeds "vasanta") .«aṇ», .«aṇ»⟩, rfl⟩
  · exact ⟨⟨useMark (seeds "hemanta") .«vuñ», .«aṇ»⟩, rfl⟩

/-! ### A single debt inventory

Use B082.select for the lexical inventory. Its vuñ is shared between
4.3.49 and 4.3.50. Isolate the second group by the presence of ṭhañ.
The independent repayment check verifies that the actual analysis is
a debt in a locative of time, prior to asking for this inventory. -/

def inventory (s : String) :=
  B082.select (.time s) .loc (.due .debt)

theorem debtTest (s : String) :
    (inventory s).contains .«ṭhañ» = true ↔ s = "saṃvatsara" ∨ s = "āgrahāyaṇī" := by
  by_cases h : s = "saṃvatsara" ∨ s = "āgrahāyaṇī"
  · simp [inventory, B082.debtAlternatives _ h, h]
  · have splitList : inventory s =
        (if s ∈ ["kalāpin","aśvattha","yavabusa"] then [.vun] else []) ++
        (if s ∈ ["grīṣma","avarasamā"] then [.«vuñ»] else []) ++
        (if s ∈ ["saṃvatsara","āgrahāyaṇī"] then [.«ṭhañ»,.«vuñ»] else []) := rfl
    simp [splitList, h]

def dueVun (q : Ask) :=
  give q (openFor .repayment q.input && (inventory q.input.stem).contains .vun) [.vun]

def dueVunj (q : Ask) :=
  let xs := inventory q.input.stem
  give q (openFor .repayment q.input && xs.contains .«vuñ» && !xs.contains .«ṭhañ») [.«vuñ»]

def dueTwo (q : Ask) :=
  give q (openFor .repayment q.input && (inventory q.input.stem).contains .«ṭhañ»)
    [.«ṭhañ»,.«vuñ»]

def peacockTime (q : Ask) : Prop :=
  Repayment q.input ∧ (q.input.stem = "kalāpin" ∨ q.input.stem = "aśvattha" ∨
    q.input.stem = "yavabusa") ∧ Offer q .vun

def yearTime (q : Ask) : Prop :=
  Repayment q.input ∧ (q.input.stem = "grīṣma" ∨ q.input.stem = "avarasamā") ∧
    Offer q .«vuñ»

def twoDates (q : Ask) : Prop :=
  Repayment q.input ∧ (q.input.stem = "saṃvatsara" ∨ q.input.stem = "āgrahāyaṇī") ∧
    Pair q .«ṭhañ» .«vuñ»

private def due (s : String) (t : TimeKind := .direct) : Frame :=
  {stem := s, time := t, relation := .payable .debt}

-- coverage: 4.3.48 | exactPeacock | The three named expressions, used temporally, take vun for a debt payable then.
-- reading: 4.3.48 | exactPeacock | Kāśikā takes kalāpin, aśvattha and yavabusa as pointing to times by association. | Lexeme, temporal use, debt due and locative analysis. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactPeacock : RuleExact "4.3.48" dueVun peacockTime := by
  constructor
  · intro q
    simp [dueVun, single, exactRepayment.iff_spec, inventory, B082.debtVun, peacockTime, and_assoc]
  · exact ⟨useMark (due "kalāpin" .associated) .vun, rfl⟩
  · exact ⟨useMark (due "kalāpin" .nonTemporal) .vun, rfl⟩

/-- Avarasamā has final long ā, see the Bālamanoramā at
https://ashtadhyayi.com/sutraani/4/3/49 . The competing explanations of
the year it designates do not split the lexical prescription. -/
-- coverage: 4.3.49 | exactYear | Grīṣma and avarasamā select vuñ for a debt due, displacing the distinct seasonal and ordinary temporal defaults.
-- reading: 4.3.49 | exactYear | Kāśikā on the marker change from vun for vṛddhi and on samā as a year. | Analyzed lexeme, temporal meaning, locative case, payable debt and dependency. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactYear : RuleExact "4.3.49" dueVunj yearTime := by
  constructor
  · intro q
    have test (s : String) : ((inventory s).contains .«vuñ» = true ∧
        ¬(inventory s).contains .«ṭhañ» = true) ↔ s = "grīṣma" ∨ s = "avarasamā" := by
      rw [debtTest]
      simp [inventory, B082.debtVunj]
      constructor
      · rintro ⟨g,ha,hb⟩
        rcases g with h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact (ha h).elim
        · exact (hb h).elim
      · rintro (rfl | rfl) <;> simp
    simp only [dueVunj, single, exactRepayment.iff_spec, Bool.and_eq_true,
      Bool.not_eq_true', ← Bool.not_eq_true, yearTime, and_assoc]
    rw [← and_assoc (a := (inventory _).contains .«vuñ» = true), test]
  · exact ⟨useMark (due "avarasamā") .«vuñ», rfl⟩
  · exact ⟨useMark (due "grīṣma" .season) .vun, rfl⟩

/-- The explicit ṭhañ excludes aṇ even when fruit is the debt.
The Padamañjarī explains the contrast on the branch without vuñ,
so both marked offers remain. See https://ashtadhyayi.com/padamanjari/16 . -/
-- coverage: 4.3.50 | exactAnnualPair | Saṃvatsara and āgrahāyaṇī offer ṭhañ and vuñ for a debt due, excluding aṇ even for fruit.
-- reading: 4.3.50 | exactAnnualPair | Kāśikā and Padamañjarī take ca to retain vuñ and the explicit ṭhañ to displace 4.3.16 where applicable. | Time lexeme, supporting case, debt due and dependency. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactAnnualPair : RuleExact "4.3.50" dueTwo twoDates := by
  constructor
  · intro q
    simp only [dueTwo, double, Bool.and_eq_true, exactRepayment.iff_spec, debtTest,
      twoDates, and_assoc]
  · exact ⟨useMark (due "āgrahāyaṇī") .«vuñ», rfl⟩
  · exact ⟨useMark {due "saṃvatsara" with target := .fruit} .«aṇ», rfl⟩


/-! ## General śaiṣika choices

These do not require a particular one of the locative meanings.
For examples of an unrestricted residual sense we use possession
under 4.3.120 with its genitive source. -/

private def possession (s : String) : Frame :=
  {stem := s, relation := .remaining .gen, role := .gen}

inductive MiddleUse where
  | position | justMeasure | other
  deriving DecidableEq

structure Middle extends Ask where
  sense : MiddleUse

def middle (special : Bool) (q : Middle) :=
  let aff := if q.sense == .justMeasure then Mark.plainA else .ma
  give q.toAsk (active q.input && q.input.stem == "madhya" &&
    ((aff == .plainA) == special)) [aff]

def middleReading (q : Middle) : Prop :=
  Residual q.input ∧ q.input.stem = "madhya" ∧ q.sense ≠ .justMeasure ∧ Offer q.toAsk .ma

def measureReading (q : Middle) : Prop :=
  Residual q.input ∧ q.input.stem = "madhya" ∧ q.sense = .justMeasure ∧ Offer q.toAsk .plainA

-- coverage: 4.3.8 | exactMiddle | Madhya selects ma over ordinary aṇ outside the special measure sense of the next rule.
-- reading: 4.3.8 | exactMiddle | Kāśikā on the śaiṣika exception, with 4.3.9 reserved, excluding the independent additions for other bases. | Analyzed lexeme, intended use, relevant case and semantic support. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactMiddle : RuleExact "4.3.8" (middle false) middleReading := by
  constructor
  · intro q; cases h : q.sense <;> simp [middle, single, h, active_iff, middleReading, and_assoc]
  · exact ⟨⟨useMark (possession "madhya") .ma, .position⟩, rfl⟩
  · exact ⟨⟨useMark (possession "madhya") .ma, .justMeasure⟩, rfl⟩

-- coverage: 4.3.9 | exactMeasure | Madhya instead takes plain a for appropriateness or just measure in the intended derivative sense.
-- reading: 4.3.9 | exactMeasure | Kāśikā on sāṃpratika as fitting or balanced, including degree and dimension between extremes. | Independent value judgment expressed by the derivative, source lexical identity and residual construction. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactMeasure : RuleExact "4.3.9" (middle true) measureReading := by
  constructor
  · intro q; cases h : q.sense <;> simp [middle, single, h, active_iff, measureReading, and_assoc]
  · exact ⟨⟨useMark {stem := "madhya"} .plainA, .justMeasure⟩, rfl⟩
  · exact ⟨⟨useMark {stem := "madhya"} .«aṇ», .justMeasure⟩, rfl⟩

inductive Water where
  | sea | river | lake | other
  deriving DecidableEq

structure Island extends Ask where
  nearby : List Water

def island (q : Island) :=
  give q.toAsk (active q.input && q.input.stem == "dvīpa" && q.nearby.contains .sea)
    [.«yañ»]

def seaReading (q : Island) : Prop :=
  Residual q.input ∧ q.input.stem = "dvīpa" ∧ Water.sea ∈ q.nearby ∧ Offer q.toAsk .«yañ»

-- coverage: 4.3.10 | exactSea | A dvīpa near the sea selects yañ irrespective of the human or nonhuman denotation.
-- reading: 4.3.10 | exactSea | Kāśikā reads anusamudram as proximity of the island to the sea, displacing both aṇ and human vuñ. | Geographic surroundings of the source, stem and supported residual construction. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactSea : RuleExact "4.3.10" island seaReading := by
  constructor
  · intro q; simp [island, single, active_iff, seaReading, and_assoc]
  · exact ⟨⟨useMark {stem := "dvīpa"} .«yañ», [.river,.sea]⟩, rfl⟩
  · exact ⟨⟨useMark {stem := "dvīpa"} .«yañ», [.river]⟩, rfl⟩

/-! ### Temporal sources

The kāla heading continues through 4.3.24. Only the source must
denote time. In particular the supporting case may be nominative
for 4.3.52. The general temporal proposal of 4.3.11 is tested at
its own stage, before the exceptions. -/

def clock (f : Frame) := active f && temporal f

def TimeSource (f : Frame) := Residual f ∧ Temporal f

theorem clock_iff (f : Frame) : clock f = true ↔ TimeSource f := by
  simp [clock, TimeSource, active_iff, temporal_iff]

private def during (s : String) (k : TimeKind := .direct) : Frame :=
  {stem := s, time := k, relation := .remaining .loc}

def timeDefault (q : Ask) := give q (clock q.input) [.«ṭhañ»]

def timeReading (q : Ask) : Prop := TimeSource q.input ∧ Offer q .«ṭhañ»

-- coverage: 4.3.11 | exactTime | Default ṭhañ for every śaiṣika source denoting a time, directly or through association.
-- reading: 4.3.11 | exactTime | Kāśikā includes guṇavṛtti and replaces aṇ and vṛddha cha at this stage, before temporal exceptions. | Analysis of temporal reference, supporting dependency, relation and case. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactTime : RuleExact "4.3.11" timeDefault timeReading := by
  constructor
  · intro q; simp [timeDefault, timeReading, single, clock_iff]
  · exact ⟨useMark (during "kadambapuṣpa" .associated) .«ṭhañ», rfl⟩
  · exact ⟨useMark (during "kadambapuṣpa" .nonTemporal) .«ṭhañ», rfl⟩

def autumnClass : Denotation → B080.Referent
  | .rite => .rite
  | .devotee => .devotee
  | .illness => .illness
  | .sunshine => .sunshine
  | _ => .other

/-- Classify the exceptional autumn branches by the alternatives
exhibited in B080. Empty and solely seasonal menus are not awards
under either 4.3.12 or 4.3.13. -/
def autumn (optional : Bool) (q : Ask) :=
  let f := q.input
  let menu := B080.timePlans "śarad" f.style (autumnClass f.target)
  let ok := clock f && f.stem == "śarad"
  if optional then
    give q (ok && menu == [B080.plain .thaJ, B080.plain .aN]) [.«ṭhañ», .«aṇ»]
  else give q (ok && menu == [B080.plain .thaJ]) [.«ṭhañ»]

def ritual (q : Ask) : Prop :=
  TimeSource q.input ∧ q.input.stem = "śarad" ∧ q.input.target = .rite ∧ Offer q .«ṭhañ»

def heat (q : Ask) : Prop :=
  TimeSource q.input ∧ q.input.stem = "śarad" ∧
    (q.input.target = .illness ∨ q.input.target = .sunshine) ∧ Pair q .«ṭhañ» .«aṇ»

private def autumnSource (r : Denotation) : Frame :=
  {during "śarad" .season with target := r}

theorem autumn_menu (r : B080.Register) (d : Denotation) :
    let m := B080.timePlans "śarad" r (autumnClass d)
    (m = [B080.plain .thaJ] ↔ d = .rite) ∧
    (m = [B080.plain .thaJ, B080.plain .aN] ↔ d = .illness ∨ d = .sunshine) := by
  cases d <;> cases r <;> decide

-- coverage: 4.3.12 | exactAutumnRite | Śarad selects ṭhañ for the śrāddha rite, excluding the devotee reading.
-- reading: 4.3.12 | exactAutumnRite | Kāśikā restricts śrāddha to the action, displacing seasonal aṇ. | Autumn lexeme, temporal reading, denotation of the derivative and supported residual analysis. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactAutumnRite : RuleExact "4.3.12" (autumn false) ritual := by
  constructor
  · intro q
    simp [autumn, single, clock_iff, ritual, (autumn_menu _ _).1, and_assoc]
  · exact ⟨useMark (autumnSource .rite) .«ṭhañ», rfl⟩
  · exact ⟨useMark (autumnSource .devotee) .«ṭhañ», rfl⟩

-- coverage: 4.3.13 | exactAutumnHeat | Disease and the sun's heat allow both ṭhañ and seasonal aṇ after śarad.
-- reading: 4.3.13 | exactAutumnHeat | Kāśikā carries śarad and takes vibhāṣā as the optional exception to 4.3.16. | Autumn lexeme, time, referent, relation and support. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactAutumnHeat : RuleExact "4.3.13" (autumn true) heat := by
  constructor
  · intro q
    simp [autumn, double, clock_iff, heat, (autumn_menu _ _).2, and_assoc]
  · exact ⟨useMark (autumnSource .sunshine) .«aṇ», rfl⟩
  · exact ⟨useMark (autumnSource .other) .«ṭhañ», rfl⟩

def night (q : Ask) :=
  give q (clock q.input && ["niśā","pradoṣa"].contains q.input.stem) [.«ṭhañ», .«aṇ»]

def nightReading (q : Ask) : Prop :=
  TimeSource q.input ∧ (q.input.stem = "niśā" ∨ q.input.stem = "pradoṣa") ∧
    Pair q .«ṭhañ» .«aṇ»

-- coverage: 4.3.14 | exactNight | Niśā and pradoṣa make temporal ṭhañ optional with aṇ retained, without the preceding disease or heat restriction.
-- reading: 4.3.14 | exactNight | Kāśikā on the option in place of obligatory ṭhañ, before more specific prescriptions. | Temporal source lexeme and supported śaiṣika construction. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactNight : RuleExact "4.3.14" night nightReading := by
  constructor
  · intro q; simp [night, double, clock_iff, nightReading, and_assoc]
  · exact ⟨useMark (during "niśā") .«aṇ», rfl⟩
  · exact ⟨useMark (during "pradoṣa") .«ṭhak», rfl⟩


/-- Tuṭ contributes t at the front of the **substituted exponent**,
never to the source. We record the underlying marker and actual
augmentation separately. See Nyāsa at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.15.htm
and https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.23.htm . -/
def exponent : Action → Option String
  | .attach _ _ front .«ṭhañ» => some (String.mk front ++ "ika")
  | .attach _ _ front .«ṭyu» | .attach _ _ front .«ṭyul» =>
    some (String.mk front ++ "ana")
  | .attach _ _ front .tyap => some (String.mk front ++ "tya")
  | _ => none

def tana (f : Frame) : List Action := [augmented f .«ṭyu», augmented f .«ṭyul»]

def tomorrow (q : Ask) :=
  let f := q.input
  award q (clock f && f.stem == "śvas")
    (augmented f .«ṭhañ» :: plain f .tyap :: tana f)

def TanaChoice (q : Ask) (base : String) : Prop :=
  q.answer = .attach q.input.source base ['t'] .«ṭyu» ∨
  q.answer = .attach q.input.source base ['t'] .«ṭyul»

def tomorrowReading (q : Ask) : Prop :=
  TimeSource q.input ∧ q.input.stem = "śvas" ∧
    (Retain q ∨ q.answer = augmented q.input .«ṭhañ» ∨
      q.answer = plain q.input .tyap ∨ TanaChoice q q.input.stem)

-- coverage: 4.3.15 | exactTomorrow | Śvas offers ṭhañ with tuṭ, unaugmented tyap and the two independently augmented ṭyu and ṭyul alternatives.
-- reading: 4.3.15 | exactTomorrow | Kāśikā on vibhāṣā, with 4.2.105 tyap and 4.3.23 options where neither earlier offer is taken. | The temporal indeclinable śvas as a lexeme, supporting analysis and proposed source, suffix and augment. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactTomorrow : RuleExact "4.3.15" tomorrow tomorrowReading := by
  constructor
  · intro q
    simp [tomorrow, awarded, clock_iff, tana, augmented, tomorrowReading, TanaChoice, and_assoc]
  · exact ⟨⟨{during "śvas" with indecl := true}, .attach 1 "śvas" ['t'] .«ṭhañ»⟩, rfl⟩
  · exact ⟨useMark {during "śvas" with indecl := true} .«ṭhañ», rfl⟩

theorem tomorrow_exponents (q : Ask) (h : tomorrow q = true) :
    Retain q ∨ exponent q.answer = some "tika" ∨
      exponent q.answer = some "tya" ∨ exponent q.answer = some "tana" := by
  rcases (exactTomorrow.iff_spec q).mp h with ⟨_,_,h | h | h | h | h⟩
  · exact Or.inl h
  all_goals rw [h]; simp [exponent, plain, augmented] <;> decide

/-- Saṃvatsara is conditional. Pratipad is the stem (pratipat
in pause), and the shortened spelling of amāvāsyā counts by the
analysis of the Kāśikā at 4.3.30. -/
def junctions : List String :=
  ["sandhivelā","sandhyā","amāvāsyā","amāvasyā","trayodaśī","caturdaśī",
    "pañcadaśī","paurṇamāsī","pratipad"]

def seasonalDefault (q : Ask) :=
  let f := q.input
  let junction := junctions.contains f.stem ||
    f.stem == "saṃvatsara" && [Denotation.fruit,.parvan].contains f.target
  give q (clock f && (junction || [TimeKind.season,.star].contains f.time)) [.«aṇ»]

def Junction (f : Frame) : Prop :=
  f.stem = "sandhivelā" ∨ f.stem = "sandhyā" ∨ f.stem = "amāvāsyā" ∨
  f.stem = "amāvasyā" ∨ f.stem = "trayodaśī" ∨ f.stem = "caturdaśī" ∨
  f.stem = "pañcadaśī" ∨ f.stem = "paurṇamāsī" ∨ f.stem = "pratipad" ∨
  (f.stem = "saṃvatsara" ∧ (f.target = .fruit ∨ f.target = .parvan))

def starOrSeason (q : Ask) : Prop :=
  TimeSource q.input ∧
    (Junction q.input ∨ q.input.time = .season ∨ q.input.time = .star) ∧ Offer q .«aṇ»

-- coverage: 4.3.16 | exactSeason | Temporal sandhivelādi, ṛtu and nakṣatra take aṇ over ṭhañ and cha, with saṃvatsara in the group only for fruit or parvan.
-- reading: 4.3.16 | exactSeason | Kāśikā's gaṇa and conditional gaṇasūtra, including the new-moon variant recognized at 4.3.30, before particular exceptions. | Normalized lexemes, independent season and star-time classifications, derivative denotation, case and support. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactSeason : RuleExact "4.3.16" seasonalDefault starOrSeason := by
  constructor
  · intro q
    simp [seasonalDefault, clock_iff, single, junctions, starOrSeason, Junction, or_assoc, and_assoc]
  · exact ⟨useMark {during "saṃvatsara" with target := .parvan} .«aṇ», rfl⟩
  · exact ⟨useMark (during "saṃvatsara") .«aṇ», rfl⟩

def rainSeason (q : Ask) :=
  give q (clock q.input && q.input.stem == "prāvṛṣ") [.«eṇya»]

def rainsReading (q : Ask) : Prop :=
  TimeSource q.input ∧ q.input.stem = "prāvṛṣ" ∧ Offer q .«eṇya»

-- coverage: 4.3.17 | exactRain | Temporal prāvṛṣ selects eṇya over seasonal aṇ at the general śaiṣika stage.
-- reading: 4.3.17 | exactRain | Kāśikā on the exception to ṛtu aṇ, before the birth-specific replacement of 4.3.26. | Rainy-season lexeme, temporal use and supported construction. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactRain : RuleExact "4.3.17" rainSeason rainsReading := by
  constructor
  · intro q; simp [rainSeason, single, clock_iff, rainsReading, and_assoc]
  · exact ⟨useMark (during "prāvṛṣ" .season) .«eṇya», rfl⟩
  · exact ⟨useMark (during "prāvṛṣ" .season) .«aṇ», rfl⟩

/-- The lexeme varṣā is the feminine plural rains, distinct from
varṣa 'year'. See the Bālamanoramā on the plural at
https://sanskritvidya.com/panini/4/3/18 . -/
def rains (style : B080.Register) (q : Ask) :=
  let f := q.input
  let mark := if f.style == .vedic then Mark.«ṭhañ» else .«ṭhak»
  give q (clock f && f.stem == "varṣā" && f.style == style) [mark]

def ordinaryRains (q : Ask) : Prop :=
  TimeSource q.input ∧ q.input.stem = "varṣā" ∧ q.input.style = .ordinary ∧ Offer q .«ṭhak»

def vedicRains (q : Ask) : Prop :=
  TimeSource q.input ∧ q.input.stem = "varṣā" ∧ q.input.style = .vedic ∧ Offer q .«ṭhañ»

private def rainsIn (r : B080.Register) : Frame := {during "varṣā" .season with style := r}

-- coverage: 4.3.18 | exactOrdinaryRains | The temporal plural rains varṣā take ṭhak where 4.3.19 does not intervene.
-- reading: 4.3.18 | exactOrdinaryRains | Kāśikā on seasonal aṇ displaced in ordinary language, reserving Vedic ṭhañ. | Lexeme of the feminine plural rains, register, time and supported śaiṣika construction. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactOrdinaryRains : RuleExact "4.3.18" (rains .ordinary) ordinaryRains := by
  constructor
  · intro q
    cases h : q.input.style <;> simp [rains, single, h, clock_iff, ordinaryRains, and_assoc]
  · exact ⟨useMark (rainsIn .ordinary) .«ṭhak», rfl⟩
  · exact ⟨useMark (rainsIn .vedic) .«ṭhak», rfl⟩

-- coverage: 4.3.19 | exactVedicRains | The Vedic rains lexeme takes ṭhañ instead of ṭhak, retaining the distinct marker for accent.
-- reading: 4.3.19 | exactVedicRains | Kāśikā carries plural varṣā and uses chandas as the register condition. | Lexeme of the feminine plural rains, register, time and supported śaiṣika construction. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactVedicRains : RuleExact "4.3.19" (rains .vedic) vedicRains := by
  constructor
  · intro q
    cases h : q.input.style <;> simp [rains, single, h, clock_iff, vedicRains, and_assoc]
  · exact ⟨useMark (rainsIn .vedic) .«ṭhañ», rfl⟩
  · exact ⟨useMark (rainsIn .ordinary) .«ṭhañ», rfl⟩

/-- Only hemanta inherits sarvatra from 4.3.22. -/
def coldMark (winter : Bool) (q : Ask) :=
  let f := q.input
  give q (clock f && (f.style == .vedic || winter) &&
    f.stem == (if winter then "hemanta" else "vasanta")) [.«ṭhañ»]

def vedicSpring (q : Ask) : Prop :=
  TimeSource q.input ∧ q.input.style = .vedic ∧ q.input.stem = "vasanta" ∧ Offer q .«ṭhañ»

def winterIka (q : Ask) : Prop :=
  TimeSource q.input ∧ q.input.stem = "hemanta" ∧ Offer q .«ṭhañ»

-- coverage: 4.3.20 | exactSpring | Vasanta takes the special ṭhañ in the Vedic register alone.
-- reading: 4.3.20 | exactSpring | Kāśikā continues chandasi and ṭhañ, displacing seasonal aṇ. | Spring lexeme, register, temporal denotation and supported construction. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactSpring : RuleExact "4.3.20" (coldMark false) vedicSpring := by
  constructor
  · intro q; simp [coldMark, single, clock_iff, vedicSpring, and_assoc]
  · exact ⟨useMark {during "vasanta" .season with style := .vedic} .«ṭhañ», rfl⟩
  · exact ⟨useMark (during "vasanta" .season) .«ṭhañ», rfl⟩

-- coverage: 4.3.21 | exactWinterIka | The ṭhañ branch for hemanta applies in Vedic and ordinary language, kept separate from the two aṇ branches.
-- reading: 4.3.21 | exactWinterIka | Kāśikā at 4.3.21 and 4.3.22 applies sarvatra to the preceding hemanta rule too, without extending it to vasanta. | Early-winter lexeme, temporal use, analysis and register. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactWinterIka : RuleExact "4.3.21" (coldMark true) winterIka := by
  constructor
  · intro q; simp [coldMark, single, clock_iff, winterIka, and_assoc]
  · exact ⟨useMark (during "hemanta" .season) .«ṭhañ», rfl⟩
  · exact ⟨useMark (during "vasanta" .season) .«ṭhañ», rfl⟩

def winter (q : Ask) :=
  let f := q.input
  let b := String.mk (f.stem.toList.filter (· != 't'))
  award q (clock f && f.stem == "hemanta")
    [plain f .«ṭhañ», plain f .«aṇ», .attach f.source b [] .«aṇ»]

def winterReading (q : Ask) : Prop :=
  TimeSource q.input ∧ q.input.stem = "hemanta" ∧
    (Pair q .«ṭhañ» .«aṇ» ∨ q.answer = .attach q.input.source "hemana" [] .«aṇ»)

-- coverage: 4.3.22 | exactWinter | In both registers retain ṭhañ and seasonal aṇ on hemanta and add aṇ with the t removed only there.
-- reading: 4.3.22 | exactWinter | Kāśikā's three alternatives, distinguishing unmodified ṛtu aṇ from aṇ coupled with t-lopa. | Early-winter lexeme, time, supporting analysis and proposed post-edit base and affix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactWinter : RuleExact "4.3.22" winter winterReading := by
  constructor
  · intro q
    have drop : String.mk ("hemanta".toList.filter (· != 't')) = "hemana" := rfl
    by_cases h : q.input.stem = "hemanta" <;>
      simp [winter, awarded, clock_iff, winterReading, h, drop, Pair, or_assoc]
  · exact ⟨⟨during "hemanta" .season, .attach 1 "hemana" [] .«aṇ»⟩, rfl⟩
  · exact ⟨⟨during "hemanta" .season, .attach 1 "hemana" [] .«ṭhañ»⟩, rfl⟩


/-! ### Ṭyu and ṭyul

The Kāśikā distinguishes indeclinable sāyam from the noun sāya,
for which it stipulates the form in -m. Likewise the other named
bases have their own stipulated endings. Nyāsa ad 4.3.23 explicitly
uses the nonlocative prāhṇaḥ soḍho 'sya, so 4.3.23 should not be
implemented merely by retaining a locative. The day parts of 4.3.24
are different. Their ordinary locative retention belongs to 6.3.17.
-/

def stipulated (f : Frame) : Option String :=
  if f.stem == "sāya" then some "sāyam"
  else if f.stem == "cira" then some "ciram"
  else if f.stem == "prāhṇa" then some "prāhṇe"
  else if f.stem == "praga" then some "prage"
  else if f.indecl then some f.stem
  else none

def adverb (q : Ask) :=
  match stipulated q.input with
  | none => false
  | some b => award q (clock q.input) (tana {q.input with stem := b})

def Shape (f : Frame) (b : String) : Prop :=
  (f.stem = "sāya" ∧ b = "sāyam") ∨ (f.stem = "cira" ∧ b = "ciram") ∨
  (f.stem = "prāhṇa" ∧ b = "prāhṇe") ∨ (f.stem = "praga" ∧ b = "prage") ∨
  (f.stem ∉ ["sāya", "cira", "prāhṇa", "praga"] ∧ f.indecl = true ∧ b = f.stem)

theorem shape_iff (f : Frame) (b : String) : stipulated f = some b ↔ Shape f b := by
  simp only [stipulated, beq_iff_eq]
  repeat' split
  all_goals simp_all [Shape] <;> exact eq_comm

def adverbReading (q : Ask) : Prop :=
  TimeSource q.input ∧ ∃ b, Shape q.input b ∧ (Retain q ∨ TanaChoice q b)

-- coverage: 4.3.23 | exactAdverb | For temporal indeclinables and four named time nouns select ṭyu or ṭyul with tuṭ and the stipulated m or e endings on the named nouns.
-- reading: 4.3.23 | exactAdverb | Kāśikā's separate avyaya class and four nipātanas, including nonlocative prāhṇe and prage, excluding independent vārttikas. | Citation stems before stipulation, independent avyaya classification, time denotation and residual case frame. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactAdverb : RuleExact "4.3.23" adverb adverbReading := by
  constructor
  · intro q
    cases h : stipulated q.input <;>
      simp [adverb, h, awarded, clock_iff, tana, augmented, adverbReading, ← shape_iff, TanaChoice]
  · exact ⟨⟨{stem := "prāhṇa", relation := .accustomed .gen, role := .nom, time := .direct},
      .attach 1 "prāhṇe" ['t'] .«ṭyu»⟩, rfl⟩
  · exact ⟨⟨{during "divā" with indecl := true}, .attach 1 "divā" [] .«ṭyul»⟩, rfl⟩

def dayParts (q : Ask) :=
  award q (clock q.input && B080.dayParts.contains q.input.stem)
    (plain q.input .«ṭhañ» :: tana q.input)

def dayReading (q : Ask) : Prop :=
  TimeSource q.input ∧ (q.input.stem = "pūrvāhṇa" ∨ q.input.stem = "aparāhṇa") ∧
    (Offer q .«ṭhañ» ∨ TanaChoice q q.input.stem)

-- coverage: 4.3.24 | exactDayParts | Pūrvāhṇa and aparāhṇa retain ṭhañ alongside ṭyu and ṭyul with tuṭ, before independent locative retention.
-- reading: 4.3.24 | exactDayParts | Kāśikā takes vibhāṣā over 4.3.11 and distinguishes the separate locative aluk of 6.3.17. | Temporal lexeme and supported residual analysis including nonlocative readings. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactDayParts : RuleExact "4.3.24" dayParts dayReading := by
  constructor
  · intro q
    simp [dayParts, B080.dayParts, awarded, clock_iff, dayReading, Offer, tana, TanaChoice,
      augmented, and_assoc, or_assoc]
  · exact ⟨useMark (during "pūrvāhṇa") .«ṭhañ», rfl⟩
  · exact ⟨⟨during "aparāhṇa", .attach 1 "aparāhṇe" ['t'] .«ṭyu»⟩, rfl⟩


end Panini.Certified.OriginSense
