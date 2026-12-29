import Std

/-!
# 4.2.53–72 · conditions on taddhita formation

Text and numbering from the project snapshot of
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt

Interpretations and test contrasts follow the Kāśikā-vṛtti ad 4.2.53–72 at
https://sa.wikisource.org/wiki/काशिका/चतुर्थोऽध्यायः/द्वितीयः_पादः
and the individual commentaries at Sanskrit Documents, e.g.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.65.htm
and https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.72.htm .

The inputs are parsed paraphrases with the base's case supplied independently.
We assume semantic connection, intended use and the choice of derivation
(4.1.82). We compute local affix candidates before marker removal, accent,
feminine formation or phonological changes. The default aṇ of 4.1.83 is
used only within the indicated fragments, ignoring outside competitors.
No result here rules out a derivation elsewhere in the grammar.

Affix names and strings used in sound calculations are in SLP1, one
character per sound. Thus aR = अण्, aY = अञ्, Ra = ण, Ya = ञ, Wak = ठक्.
-/

namespace Panini.Batch.B075

inductive Vibhakti where
  | nom | acc | instr | gen | other
  deriving DecidableEq, Repr

inductive Affix where
  | aR | aY | vuY | viDal | Baktal | Ra | Ya | Wak | vun | ini
  deriving DecidableEq, Repr

def license {α : Type} (value : α) (p : Prop) [Decidable p] : Option α :=
  if p then some value else none

@[simp] theorem license_some {α : Type} (a b : α) (p : Prop) [Decidable p] :
    license a p = some b ↔ p ∧ a = b := by
  by_cases h : p <;> simp [license, h]

/-! ## The territory of a group, 4.2.52 carried into 4.2.53–54

Only samples from the three lists are recognized. The Kāśikā treats
rājanyādi as open and explicitly includes Mālava. The last two lists are
paired in order with vidhal and bhaktal. Spellings here are in IAST.
-/

def territory (v : Vibhakti) (isLand : Bool) (group : String) : Option Affix :=
  if v = .gen ∧ isLand = true then
    match group with
    | "rājanya" | "devayāna" | "mālava" => some .vuY
    | "bhauriki" | "vaipeya" => some .viDal
    | "aiṣukāri" | "sārasyāyana" => some .Baktal
    | _ => none
  else none

-- coverage: 4.2.53 | territoryVuY | Genitive and land restrictions on vuñ for three examples including Mālava.
theorem territoryVuY (v : Vibhakti) (land : Bool) (x : String)
    (hx : x ∈ ["rājanya", "devayāna", "mālava"]) :
    territory v land x = license .vuY (v = .gen ∧ land = true) := by
  simp at hx
  rcases hx with rfl | rfl | rfl <;> rfl

-- coverage: 4.2.54 | pairedTerritories | Two members per list paired with vidhal and bhaktal under the same territory restrictions.
theorem pairedTerritories (v : Vibhakti) (land : Bool) :
    (∀ x ∈ ["bhauriki", "vaipeya"],
      territory v land x = license .viDal (v = .gen ∧ land = true)) ∧
    (∀ x ∈ ["aiṣukāri", "sārasyāyana"],
      territory v land x = license .Baktal (v = .gen ∧ land = true)) := by
  constructor <;> intro x hx <;> simp at hx <;> rcases hx with rfl | rfl <;> rfl

example : territory .gen true "aiṣukāri" ≠ some .viDal ∧
    territory .gen true "bhauriki" ≠ some .Baktal := by decide

/-! ## Two readings of so 'sya, and the feminine locative readings

In 4.2.55 `sequence` lists potential designators in order. The first
position matters and a word in that position need not name a metre.
We omit neuter svārtha. For 4.2.56 the base must name either the goal
or a fighter in the battle. Unrelated participants do not qualify.
-/

inductive Designator where
  | metre (name : String)
  | word (name : String)
  deriving DecidableEq, Repr

inductive Referent where
  | song (isPragatha : Bool) (sequence : List Designator)
  | event (isBattle : Bool) (goals fighters : List String)

def soAsya (v : Vibhakti) (base : String) : Referent → Option Affix
  | .song pragatha seq =>
      license .aR (v = .nom ∧ pragatha = true ∧ seq.head? = some (.metre base))
  | .event battle goals fighters =>
      license .aR (v = .nom ∧ battle = true ∧ (base ∈ goals ∨ base ∈ fighters))

-- coverage: 4.2.55 | firstMetre | An opening metre licenses default aṇ for a pragātha independently of the rest.
theorem firstMetre (v : Vibhakti) (p : Bool) (x m : String) (rest : List Designator) :
    soAsya v x (.song p (.metre m :: rest)) = some .aR ↔
      v = .nom ∧ p = true ∧ m = x := by
  simp [soAsya]

example (m : String) (rest : List Designator) :
    soAsya .nom m (.song true (.word m :: rest)) = none := by
  simp [soAsya, license]

example : soAsya .nom "anuṣṭubh" (.song true [.metre "paṅkti", .metre "anuṣṭubh"]) = none ∧
    soAsya .nom "paṅkti" (.song false [.metre "paṅkti"]) = none := by decide

-- coverage: 4.2.56 | battleRoles | Nominative goal or fighter licenses aṇ, with the battle condition shared by both.
theorem battleRoles (v : Vibhakti) (b : Bool) (x : String) (gs fs : List String) :
    soAsya v x (.event b gs fs) = some .aR ↔
      v = .nom ∧ b = true ∧ (x ∈ gs ∨ x ∈ fs) := by
  simp [soAsya]

example : soAsya .nom "subhadrā" (.event true ["subhadrā"] []) = some .aR ∧
    soAsya .nom "bharata" (.event true [] ["bharata"]) = some .aR ∧
    soAsya .nom "subhadrā" (.event false ["subhadrā"] []) = none ∧
    soAsya .nom "subhadrā" (.event true [] ["bharata"]) = none := by decide

/-- `action` and `object` are semantic readings. Ghañ is an independent
feature of the formation, including the final member of a compound. -/
inductive Role where
  | strikingInstrument | action | object
  deriving DecidableEq, Repr

def asyam (v : Vibhakti) (feminine game ghan : Bool) : Role → Option Affix
  | .strikingInstrument => license .Ra (v = .nom ∧ feminine = true ∧ game = true)
  | .action => license .Ya (v = .nom ∧ feminine = true ∧ ghan = true)
  | .object => none

-- coverage: 4.2.57 | strikingGame | Ṇa for a striking implement in a game, with nominative source and feminine target.
theorem strikingGame (v : Vibhakti) (f game g : Bool) (r : Role) :
    asyam v f game g r = some .Ra ↔
      r = .strikingInstrument ∧ v = .nom ∧ f = true ∧ game = true := by
  cases r <;> simp [asyam]

-- coverage: 4.2.58 | actionWithoutPlay | Ña requires both action meaning and ghañ formation but no restriction to games.
theorem actionWithoutPlay (v : Vibhakti) (f game g : Bool) (r : Role) :
    asyam v f game g r = some .Ya ↔
      r = .action ∧ v = .nom ∧ f = true ∧ g = true := by
  cases r <;> simp [asyam]

-- Daṇḍapāta on a tithi, then śyenapatana (no ghañ) and prākāra (an object).
example : asyam .nom true false true .action = some .Ya ∧
    asyam .nom true false false .action = none ∧
    asyam .nom true false true .object = none ∧
    asyam .nom true false false .strikingInstrument = none := by decide

/-! ## The student and the knower, 4.2.59–66

The lexical examples have their technical senses. Uktha refers to the
associated discipline and Vasanta to an associated text. For kramādi
we model the vun derivation only, without deciding overlap with ukthādi.
Only binary sūtra compounds are tested, with the Kāśikā's kalpa exception.

The sūtra titles in 4.2.65 need not literally end in the word sūtra.
The Kāśikā adds the numeral-base restriction, so the parsed source and
the actual penultimate sound are checked separately. The numeral
inventory is sampled. In this block lexical titles use IAST except
for `title` stems, whose SLP1 spelling is used to compute the upadhā.
-/

inductive Tradition where
  | kathaVeda | tandinBrahmana | yajnavalkyaBrahmana | paniniGrammar
  deriving DecidableEq, Repr

inductive Book where
  | simple (name : String)
  | compound (first last : String)
  | title (isSutra : Bool) (source stem : String)
  | prokta (tradition : Tradition)
  deriving Repr

/-- Local default for otherwise regular bases. The sampled special lists
apply to the represented technical texts only. -/
def simpleAffix : String → Affix
  | "agniṣṭoma" | "vājapeya" | "uktha" | "lokāyata" => .Wak
  | "krama" | "pada" | "śikṣā" | "mīmāṃsā" | "sāman" => .vun
  | "anubrāhmaṇa" => .ini
  | "vasanta" | "hemanta" | "śiśira" => .Wak
  | _ => .aR

def studyAffix : Book → Affix
  | .simple name => simpleAffix name
  | .compound x y => if y = "sūtra" ∧ x ≠ "kalpa" then .Wak else .aR
  | _ => .aR

def penultimateK (s : String) : Bool :=
  match s.toList.reverse with
  | _ :: 'k' :: _ => true
  | _ => false

def numeralSources : List String := ["tri", "catur", "aṣṭa", "daśa"]

def lukCondition : Book → Bool
  | .prokta _ => true
  | .title sutra source stem =>
      sutra && decide (source ∈ numeralSources) && penultimateK stem
  | _ => false

/-- A deleted outer affix retains its identity in the analysis. This
distinguishes it from a use with no outer affix at all. -/
inductive Analysis where
  | independent
  | overt (a : Affix)
  | elided (a : Affix)
  deriving DecidableEq, Repr

def inflect (book : Book) : Analysis :=
  if lukCondition book then .elided (studyAffix book) else .overt (studyAffix book)

def study (book : Book) (v : Vibhakti) (recites understands : Bool) : Option Analysis :=
  license (inflect book) (v = .acc ∧ (recites = true ∨ understands = true))

-- coverage: 4.2.59 | studyAlternatives | Accusative object with recitation or knowledge independently sufficient, including before luk.
theorem studyAlternatives (b : Book) (v : Vibhakti) (r u : Bool) :
    study b v r u = some (inflect b) ↔
      v = .acc ∧ (r = true ∨ u = true) := by
  simp [study]

example (b : Book) : study b .acc true false = study b .acc false true ∧
    study b .acc true false ≠ none ∧ study b .acc false false = none ∧
    study b .gen true true = none := by
  simp [study, license]

example : study (.simple "vyākaraṇa") .acc true false = some (.overt .aR) := by decide

-- coverage: 4.2.60 | sutraCompound | Ṭhak for sūtra-final binary texts under study or knowledge, excluding kalpasūtra.
theorem sutraCompound (x y : String) (v : Vibhakti) (r u : Bool) :
    study (.compound x y) v r u = some (.overt .Wak) ↔
      (v = .acc ∧ (r = true ∨ u = true)) ∧ y = "sūtra" ∧ x ≠ "kalpa" := by
  by_cases h : y = "sūtra" ∧ x ≠ "kalpa" <;>
    simp [study, inflect, studyAffix, lukCondition, h]

-- Kratu and ukthādi samples, then the explicit exception to the compound arm.
example : study (.simple "agniṣṭoma") .acc true false = some (.overt .Wak) ∧
    study (.simple "lokāyata") .acc false true = some (.overt .Wak) ∧
    study (.compound "vārttika" "sūtra") .acc true false = some (.overt .Wak) ∧
    study (.compound "kalpa" "sūtra") .acc true false = some (.overt .aR) := by decide

-- coverage: 4.2.61 | kramaStudy | The vun branch for five kramādi texts inherits both senses and the case test.
theorem kramaStudy (v : Vibhakti) (r u : Bool) (x : String)
    (hx : x ∈ ["krama", "pada", "śikṣā", "mīmāṃsā", "sāman"]) :
    study (.simple x) v r u =
      license (.overt .vun) (v = .acc ∧ (r = true ∨ u = true)) := by
  have h : inflect (.simple x) = .overt .vun := by
    simp at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
  rw [study, h]

-- coverage: 4.2.62 | anubrahmanaStudy | Ini replaces the ordinary aṇ after anubrāhmaṇa in both student and knower readings.
theorem anubrahmanaStudy (v : Vibhakti) (r u : Bool) :
    study (.simple "anubrāhmaṇa") v r u = some (.overt .ini) ↔
      v = .acc ∧ (r = true ∨ u = true) := by
  have h : inflect (.simple "anubrāhmaṇa") = .overt .ini := by decide
  simp [study, h]

-- coverage: 4.2.63 | seasonalTexts | Ṭhak after three season names referring to associated texts in the study construction.
theorem seasonalTexts (v : Vibhakti) (r u : Bool) (x : String)
    (hx : x ∈ ["vasanta", "hemanta", "śiśira"]) :
    study (.simple x) v r u =
      license (.overt .Wak) (v = .acc ∧ (r = true ∨ u = true)) := by
  have h : inflect (.simple x) = .overt .Wak := by
    simp at hx
    rcases hx with rfl | rfl | rfl <;> decide
  rw [study, h]

-- coverage: 4.2.64 | proktaLuk | The default outer affix is elided on prokta-derived texts in either 4.2.59 sense.
theorem proktaLuk (t : Tradition) (v : Vibhakti) (r u : Bool) (a : Analysis) :
    study (.prokta t) v r u = some a ↔
      (v = .acc ∧ (r = true ∨ u = true)) ∧ .elided .aR = a := by
  simp [study, inflect, lukCondition, studyAffix]

-- coverage: 4.2.65 | numberedSutraLuk | Non-prokta titles require a sūtra referent, a sampled numeral source and penultimate k for luk.
theorem numberedSutraLuk (sutra : Bool) (source stem : String) (v : Vibhakti) (r u : Bool) :
    study (.title sutra source stem) v r u = some (.elided .aR) ↔
      (v = .acc ∧ (r = true ∨ u = true)) ∧
        (sutra = true ∧ source ∈ numeralSources) ∧ penultimateK stem = true := by
  simp only [study, license_some, inflect, lukCondition, studyAffix,
    Bool.and_eq_true, decide_eq_true_eq]
  split <;> simp_all

-- Aṣṭaka against a non-numeral k-upadha and a numeral without penultimate k.
example : study (.title true "aṣṭa" "azwaka") .acc true false = some (.elided .aR) ∧
    study (.title true "mahāvārttika" "mahAvArttika") .acc true false = some (.overt .aR) ∧
    study (.title true "catur" "catuzwaya") .acc true false = some (.overt .aR) ∧
    study (.title false "aṣṭa" "azwaka") .acc true false = some (.overt .aR) := by decide

/-! For 4.2.66 we test only the independent use versus the student/knower
derivation. The Kāśikā contrasts Kaṭha and Tāṇḍin with Yājñavalkya's
Brāhmaṇas and Pāṇini's grammar. No general dating criterion or additional
Kalpa and Sūtra cases are assumed. -/

inductive Purpose where
  | alone
  | agent (v : Vibhakti) (recites understands : Bool)

def proktaUse (t : Tradition) : Purpose → Option Analysis
  | .alone =>
      match t with
      | .kathaVeda | .tandinBrahmana => none
      | .yajnavalkyaBrahmana | .paniniGrammar => some .independent
  | .agent v r u => study (.prokta t) v r u

-- coverage: 4.2.66 | proktaRestriction | In the Kaṭha and Tāṇḍin examples every accepted use has a licensed but elided outer affix.
theorem proktaRestriction (t : Tradition) (h : t = .kathaVeda ∨ t = .tandinBrahmana)
    (purpose : Purpose) (a : Analysis) :
    proktaUse t purpose = some a ↔
      a = .elided .aR ∧ ∃ r u : Bool, purpose = .agent .acc r u ∧ (r = true ∨ u = true) := by
  cases purpose with
  | alone => rcases h with rfl | rfl <;> simp [proktaUse]
  | agent v r u =>
    rw [proktaUse, proktaLuk]
    simp [eq_comm, and_comm, and_left_comm, and_assoc]

example : proktaUse .paniniGrammar .alone = some .independent ∧
    proktaUse .yajnavalkyaBrahmana .alone = some .independent ∧
    proktaUse .paniniGrammar (.agent .acc false true) = some (.elided .aR) := by decide

/-! ## Four senses in the naming of places, 4.2.67–72

The base here is a lexical object, either simple or formed with matup.
Only the pre-matup aṅga is stored in the second constructor. The supplied
geographical facts are about the intended referent and are independent of
the case of the proposed source. Multiple facts may hold simultaneously.
The resulting choices precede later special provisions, in particular the
rules for wells and rivers. No names governed by those provisions are tested.
-/

inductive Base where
  | plain (sounds : List Char)
  | matup (anga : List Char)
  deriving DecidableEq, Repr

def vowelCount (xs : List Char) : Nat :=
  (xs.filter fun x => "aAiIuUfFxXeEoO".toList.contains x).length

def placeAffix : Base → Affix
  | .plain xs =>
      match xs.reverse with
      | 'u' :: _ | 'U' :: _ => .aY
      | _ => .aR
  | .matup xs => if 3 ≤ vowelCount xs then .aY else .aR

inductive Fact where
  | present (thing : Base)
  | madeBy (agentOrCause : Base)
  | homeOf (resident : Base)
  | near (landmark : Base)
  deriving DecidableEq, Repr

def evidence (b : Base) (fs : List Fact) : Vibhakti → Bool
  | .nom => decide (.present b ∈ fs)
  | .instr => decide (.madeBy b ∈ fs)
  | .gen => decide (.homeOf b ∈ fs ∨ .near b ∈ fs)
  | _ => false

def place (land naming : Bool) (v : Vibhakti) (b : Base) (fs : List Fact) : Option Affix :=
  license (placeAffix b) (land = true ∧ naming = true ∧ evidence b fs v = true)

-- coverage: 4.2.67 | presentPlace | A content fact alone licenses a place name from the matching nominative base.
theorem presentPlace (land naming : Bool) (v : Vibhakti) (b x : Base) :
    place land naming v b [.present x] = some (placeAffix b) ↔
      land = true ∧ naming = true ∧ v = .nom ∧ b = x := by
  cases v <;> simp [place, evidence]

-- coverage: 4.2.68 | madePlace | A maker or cause alone requires the instrumental base, retaining both naming restrictions.
theorem madePlace (land naming : Bool) (v : Vibhakti) (b x : Base) :
    place land naming v b [.madeBy x] = some (placeAffix b) ↔
      land = true ∧ naming = true ∧ v = .instr ∧ b = x := by
  cases v <;> simp [place, evidence]

-- coverage: 4.2.69 | inhabitedPlace | Residence alone requires a genitive base matching the inhabitant in the place-name sense.
theorem inhabitedPlace (land naming : Bool) (v : Vibhakti) (b x : Base) :
    place land naming v b [.homeOf x] = some (placeAffix b) ↔
      land = true ∧ naming = true ∧ v = .gen ∧ b = x := by
  cases v <;> simp [place, evidence]

-- coverage: 4.2.70 | nearbyPlace | A nearby landmark alone also supplies a genitive source to the shared place-name operation.
theorem nearbyPlace (land naming : Bool) (v : Vibhakti) (b x : Base) :
    place land naming v b [.near x] = some (placeAffix b) ↔
      land = true ∧ naming = true ∧ v = .gen ∧ b = x := by
  cases v <;> simp [place, evidence]

theorem genitiveAlternatives (b : Base) (fs : List Fact) :
    place true true .gen b fs = some (placeAffix b) ↔
      .homeOf b ∈ fs ∨ .near b ∈ fs := by
  simp [place, evidence]

theorem noMereDescription (v : Vibhakti) (b : Base) (fs : List Fact) :
    place true false v b fs = none ∧ place false true v b fs = none := by
  simp [place, license]

-- coverage: 4.2.71 | uFinal | Both u and ū in final position select añ under any licensed one of the four senses.
theorem uFinal (xs : List Char) (u : Char) (hu : u = 'u' ∨ u = 'U')
    (v : Vibhakti) (fs : List Fact) :
    place true true v (.plain (xs ++ [u])) fs = some .aY ↔
      evidence (.plain (xs ++ [u])) fs v = true := by
  rcases hu with rfl | rfl <;> simp [place, placeAffix]

-- coverage: 4.2.72 | matupThreshold | Añ on a matup base requires three or more vowels in its aṅga and a licensed place-name relation.
theorem matupThreshold (xs : List Char) (v : Vibhakti) (fs : List Fact) :
    place true true v (.matup xs) fs = some .aY ↔
      evidence (.matup xs) fs v = true ∧ 3 ≤ vowelCount xs := by
  by_cases h : 3 ≤ vowelCount xs <;> simp [place, placeAffix, h]

-- Udumbara is present, Kuśāmba made the place, Vidiśā lies near it.
example :
    let u := Base.plain "udumbara".toList
    let k := Base.plain "kuSAmba".toList
    let d := Base.plain "vidiSA".toList
    let fs := [Fact.present u, .madeBy k, .near d]
    place true true .nom u fs = some .aR ∧
    place true true .instr k fs = some .aR ∧
    place true true .gen d fs = some .aR ∧
    place true true .gen k fs = none ∧
    place true true .instr d fs = none := by decide

-- Kakṣatu with final u, then the two sides of the matup threshold.
-- Counting the vowel of mat would wrongly promote ahi to three vowels.
example :
    let k := Base.plain "kakzatu".toList
    let s := Base.matup "siDraka".toList
    let a := Base.matup "ahi".toList
    vowelCount "siDraka".toList = 3 ∧
    vowelCount "ahi".toList = 2 ∧ vowelCount "ahimat".toList = 3 ∧
    place true true .nom k [.present k] = some .aY ∧
    place true true .nom s [.present s] = some .aY ∧
    place true true .nom a [.present a] = some .aR := by decide

end Panini.Batch.B075
