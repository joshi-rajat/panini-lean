import Std

/-!
# Taddhita selection in 5.1.96–115

Source text: the project's 3983-rule recension. The interpretation and
examples follow the Kāśikā on the respective rules in
https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/प्रथमः_पादः .
For the Nyāsa see the specific references below. Numbers follow the project
even where another edition counts one less.

Each operation accepts a semantic analysis of the paraphrase, including
the relation of the proposed base. The operation returns all the plans it
finds in this fragment. An empty list makes no claim about other rules.
Lexical keys are normalized citation forms in Devanagari. No accent,
phonological realization, final inflection or free paraphrase is computed.
Gaṇa entries are finite samples, with no spelling normalization at runtime.
-/

namespace Panini.Batch.B100

inductive Relation where
  | nominative | instrumental | dative | genitive | locative
  | manner  -- instrumental force without instrumental inflection in 5.1.98
  | other
  deriving DecidableEq, Repr

/-- ṭhañ, aṇ, eṇya, ṇa, yat, ukañ, ghas, cha, ikaṭ and vati respectively. -/
inductive Suffix where
  | than | an | enya | na | yat | ukan | ghas | cha | ikat | vati
  deriving DecidableEq, Repr

inductive Plan where
  | attach (suffix : Suffix)
  | prescribedStem (stem : String)
  | replaceAndAttach (replacement : String) (suffix : Suffix)
  deriving DecidableEq, Repr

def gate (condition : Prop) [Decidable condition] (plans : List Plan) : List Plan :=
  if condition then plans else []

@[simp] theorem gate_cons (p : Prop) [Decidable p] (xs : List Plan)
    (y : Plan) (ys : List Plan) :
    gate p xs = y :: ys ↔ p ∧ xs = y :: ys := by
  by_cases h : p <;> simp [gate, h]

/-!
## A gift or an obligation, 5.1.96–98

The Nyāsa on 5.1.96 traces the transfer from the bhava sense to 4.3.11,
4.3.16 and 4.3.17. We transfer only the suffix on simple stems, taking
saṃvatsara in the ordinary use illustrated there. No dvigu, special
ritual name, optional vasanta or hemanta derivation is included.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.96.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.98.htm
-/

inductive Event where
  | given | toBeDone | other
  deriving DecidableEq, Repr

def bhava (x : String) : List Plan :=
  if x = "मास" ∨ x = "संवत्सर" then [.attach .than]
  else if x = "प्रावृष्" then [.attach .enya]
  else if x = "शरद्" then [.attach .an]
  else []

def vyushtadi : List String :=
  ["व्युष्ट", "नित्य", "निष्क्रमण", "प्रवेशन", "तीर्थ", "सम्भ्रम", "आस्तरण",
   "संग्राम", "संघात", "प्रवास", "उपसंक्रमण"]

def occasion (x : String) (source : Relation) (event : Event) : List Plan :=
  gate (event ≠ .other) <|
    match source with
    | .locative => if x ∈ vyushtadi then [.attach .an] else bhava x
    | .instrumental => gate (x = "हस्त") [.attach .yat]
    | .manner => gate (x = "यथाकथाच") [.attach .na]
    | _ => []

-- coverage: 5.1.96 | borrowBhava | Both readings borrow the bhava suffix for four simple temporal stems in the locative.
theorem borrowBhava (x : String) (hx : x ∈ ["मास", "संवत्सर", "प्रावृष्", "शरद्"]) :
    occasion x .locative .given = bhava x ∧
    occasion x .locative .toBeDone = bhava x ∧ bhava x ≠ [] := by
  simp at hx
  rcases hx with rfl | rfl | rfl | rfl <;> decide

-- coverage: 5.1.97 | vyushtaLocative | Locative sample of vyuṣṭādi selects aṇ exactly for gifts and obligations.
theorem vyushtaLocative (x : String) (hx : x ∈ vyushtadi) (e : Event) :
    occasion x .locative e = [.attach .an] ↔ e = .given ∨ e = .toBeDone := by
  cases e <;> simp [occasion, hx]

-- coverage: 5.1.98 | orderedMeans | Hasta takes yat and uninflected yathākathāca takes ṇa in either reading.
theorem orderedMeans (r : Relation) (e : Event) :
    (occasion "हस्त" r e = [.attach .yat] ↔ e ≠ .other ∧ r = .instrumental) ∧
    (occasion "यथाकथाच" r e = [.attach .na] ↔ e ≠ .other ∧ r = .manner) := by
  have hh : "हस्त" ∉ vyushtadi := by decide
  have hy : "यथाकथाच" ∉ vyushtadi := by decide
  cases r <;> simp [occasion, hh, hy, bhava]

theorem noOrderedPairingOfReadings (x : String) (r : Relation) :
    occasion x r .given = occasion x r .toBeDone := by
  simp [occasion, gate]

example : occasion "प्रावृष्" .locative .given = [.attach .enya] ∧
    occasion "प्रावृष्" .instrumental .given = [] ∧
    occasion "यथाकथाच" .instrumental .toBeDone = [] := by decide

/-!
## Enhancement and capacity, 5.1.99–103

Enhancement means a gain in excellence by the specified means. Capacity
uses a dative purpose instead. The Kāśikā limits the karman use in 5.1.103
to a bow. The final complex item of santāpādi is outside the sample.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.103.htm
-/

def enhancement (x : String) (source : Relation) : List Plan :=
  gate (source = .instrumental) <|
    if x = "कर्मन्" ∨ x = "वेष" then [.attach .yat] else [.attach .than]

-- coverage: 5.1.99 | enhancementDefault | The instrumental means of enhancement takes ṭhañ outside two exceptions.
theorem enhancementDefault (x : String) (r : Relation) :
    enhancement x r = [.attach .than] ↔
      r = .instrumental ∧ x ≠ "कर्मन्" ∧ x ≠ "वेष" := by
  simp [enhancement, not_or]

-- coverage: 5.1.100 | enhancementOverride | Exactly instrumental karman and veṣa displace the enhancement default with yat.
theorem enhancementOverride (x : String) (r : Relation) :
    enhancement x r = [.attach .yat] ↔
      r = .instrumental ∧ (x = "कर्मन्" ∨ x = "वेष") := by
  by_cases h : x = "कर्मन्" <;> simp [enhancement, h]

inductive Referent where
  | bow | mantha | danda | thief | mendicant | other
  deriving DecidableEq, Repr

def santapadi : List String :=
  ["सन्ताप", "सन्नाह", "संग्राम", "संयोग", "संपराय", "संपेष", "निष्पेष",
   "निसर्ग", "असर्ग", "विसर्ग", "उपसर्ग", "उपवास", "प्रवास", "संघात", "संमोदन"]

def capacity (x : String) (source : Relation) (denotes : Referent) : List Plan :=
  gate (source = .dative) <|
    if x ∈ santapadi then [.attach .than]
    else if x = "योग" then [.attach .yat, .attach .than]
    else gate (x = "कर्मन्" ∧ denotes = .bow) [.attach .ukan]

-- coverage: 5.1.101 | capacityDefault | The single ṭhañ option in the capacity model characterizes the dative santāpādi sample.
theorem capacityDefault (x : String) (r : Relation) (d : Referent) :
    capacity x r d = [.attach .than] ↔ r = .dative ∧ x ∈ santapadi := by
  by_cases h : x ∈ santapadi
  · simp [capacity, h]
  · by_cases hy : x = "योग" <;> simp [capacity, h, hy]

-- coverage: 5.1.102 | yogaAlternatives | Dative yoga in the capacity sense retains ṭhañ alongside yat.
theorem yogaAlternatives (r : Relation) (d : Referent) :
    capacity "योग" r d = [.attach .yat, .attach .than] ↔ r = .dative := by
  have h : "योग" ∉ santapadi := by decide
  simp [capacity, h]

-- coverage: 5.1.103 | bowRestriction | For karman in the capacity sense ukañ requires a bow and the dative.
theorem bowRestriction (r : Relation) (d : Referent) :
    capacity "कर्मन्" r d = [.attach .ukan] ↔ r = .dative ∧ d = .bow := by
  have h : "कर्मन्" ∉ santapadi := by decide
  simp [capacity, h]

example : enhancement "कर्मन्" .instrumental = [.attach .yat] ∧
    capacity "कर्मन्" .instrumental .bow = [] ∧
    capacity "कर्मन्" .dative .other = [] ∧
    capacity "कर्मन्" .dative .bow = [.attach .ukan] := by decide

example : occasion "प्रवास" .locative .given = [.attach .an] ∧
    capacity "प्रवास" .dative .other = [.attach .than] := by decide

/-!
## A time belonging to something, 5.1.104–108

The first argument of tad asya has nominative support. The relation to
the bearer has genitive force. This frame continues into the purpose
rules. Following the Kāśikā at 5.1.108, length of time replaces arrival
as the predicate. The input distinguishes these two readings.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.104.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.108.htm
-/

inductive Reading where
  | arrived | longDuration | other
  deriving DecidableEq, Repr

inductive Register where
  | ordinary | vedic
  deriving DecidableEq, Repr

def tadAsya (source bearer : Relation) (plans : List Plan) : List Plan :=
  gate (source = .nominative ∧ bearer = .genitive) plans

def timeOf (x : String) (source bearer : Relation) (reading : Reading)
    (register : Register) : List Plan :=
  tadAsya source bearer <|
    match reading with
    | .arrived =>
      if x = "समय" then [.attach .than]
      else if x = "ऋतु" then
        if register = .vedic then [.attach .ghas] else [.attach .an]
      else gate (x = "काल") [.attach .yat]
    | .longDuration => gate (x = "काल") [.attach .than]
    | .other => []

-- coverage: 5.1.104 | samayaArrival | Ṭhañ on samaya requires arrival and the nominative-genitive relation.
theorem samayaArrival (s b : Relation) (p : Reading) (v : Register) :
    timeOf "समय" s b p v = [.attach .than] ↔
      (s = .nominative ∧ b = .genitive) ∧ p = .arrived := by
  cases p <;> simp [timeOf, tadAsya]

-- coverage: 5.1.105 | ordinarySeason | Only ordinary-register arrival in the inherited frame selects aṇ on ṛtu.
theorem ordinarySeason (s b : Relation) (p : Reading) (v : Register) :
    timeOf "ऋतु" s b p v = [.attach .an] ↔
      (s = .nominative ∧ b = .genitive) ∧ p = .arrived ∧ v = .ordinary := by
  cases p <;> cases v <;> simp [timeOf, tadAsya]

-- coverage: 5.1.106 | vedicSeason | The Vedic register displaces aṇ with ghas on ṛtu for arrival only.
theorem vedicSeason (s b : Relation) (p : Reading) (v : Register) :
    timeOf "ऋतु" s b p v = [.attach .ghas] ↔
      (s = .nominative ∧ b = .genitive) ∧ p = .arrived ∧ v = .vedic := by
  cases p <;> cases v <;> simp [timeOf, tadAsya]

-- coverage: 5.1.107 | kalaArrival | Kāla takes yat in the arrival reading of tad asya.
theorem kalaArrival (s b : Relation) (p : Reading) (v : Register) :
    timeOf "काल" s b p v = [.attach .yat] ↔
      (s = .nominative ∧ b = .genitive) ∧ p = .arrived := by
  cases p <;> simp [timeOf, tadAsya]

-- coverage: 5.1.108 | kalaDuration | Kāla switches to ṭhañ for long duration without requiring arrival.
theorem kalaDuration (s b : Relation) (p : Reading) (v : Register) :
    timeOf "काल" s b p v = [.attach .than] ↔
      (s = .nominative ∧ b = .genitive) ∧ p = .longDuration := by
  cases p <;> simp [timeOf, tadAsya]

theorem vedicChangeOnlyOnRtu (x : String) (s b : Relation) (p : Reading)
    (h : x ≠ "ऋतु") :
    timeOf x s b p .vedic = timeOf x s b p .ordinary := by
  cases p <;> simp [timeOf, h]

example : timeOf "ऋतु" .nominative .genitive .arrived .vedic = [.attach .ghas] ∧
    timeOf "ऋतु" .genitive .nominative .arrived .vedic = [] ∧
    timeOf "ऋतु" .nominative .genitive .longDuration .vedic = [] := by decide

/-!
## Purpose, 5.1.109–113

The caller supplies a meaningful purpose paraphrase. For an unsegmented
base the usual ṭhañ applies unless a represented exception intervenes.
The supplementary lists in the vārttikas (e.g. svargādi) are outside the
domain. Explicit left components are supported only with samāpana.
The Nyāsa distinguishes an independent word from the affix bahuc. For
ekāgāra we follow the Kāśikā's restriction to a thief and give the
prescribed stem without the marker. Feminine formation is outside scope.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.112.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.113.htm
-/

inductive Precedent where
  | bare | bahuc | pada (lemma : String)
  deriving DecidableEq, Repr

def anupravacanadi : List String :=
  ["अनुप्रवचन", "उत्थापन", "प्रवेशन", "अनुप्रवेशन", "उपस्थापन", "संवेशन",
   "अनुवेशन", "अनुवचन", "अनुवादन", "अनुवासन", "आरम्भण", "आरोहण", "प्ररोहण",
   "अन्वारोहण"]

def purpose (x : String) (prior : Precedent) (s b : Relation)
    (denotes : Referent) : List Plan :=
  tadAsya s b <|
    match prior with
    | .pada _ => gate (x = "समापन") [.attach .cha]
    | .bahuc => gate (x = "समापन") [.attach .than]
    | .bare =>
      if x ∈ anupravacanadi then [.attach .cha]
      else if x = "एकागार" then gate (denotes = .thief) [.prescribedStem "ऐकागारिक"]
      else if (x = "विशाखा" ∧ denotes = .mantha) ∨ (x = "आषाढा" ∧ denotes = .danda)
        then [.attach .an]
      else [.attach .than]

-- coverage: 5.1.109 | purposeDefault | Unsegmented purpose bases outside the represented exceptions inherit the tad asya frame for ṭhañ.
theorem purposeDefault (x : String) (s b : Relation) (d : Referent)
    (h₁ : x ∉ anupravacanadi) (h₂ : x ≠ "एकागार")
    (h₃ : ¬ ((x = "विशाखा" ∧ d = .mantha) ∨ (x = "आषाढा" ∧ d = .danda))) :
    purpose x .bare s b d = [.attach .than] ↔ s = .nominative ∧ b = .genitive := by
  simp [purpose, tadAsya, h₁, h₂, h₃]

-- coverage: 5.1.110 | purposePairing | Viśākhā and āṣāḍhā select aṇ only for mantha and daṇḍa respectively in this purpose frame.
theorem purposePairing (s b : Relation) (d : Referent) :
    (purpose "विशाखा" .bare s b d = [.attach .an] ↔
      (s = .nominative ∧ b = .genitive) ∧ d = .mantha) ∧
    (purpose "आषाढा" .bare s b d = [.attach .an] ↔
      (s = .nominative ∧ b = .genitive) ∧ d = .danda) := by
  have hv : "विशाखा" ∉ anupravacanadi := by decide
  have ha : "आषाढा" ∉ anupravacanadi := by decide
  cases d <;> simp [purpose, tadAsya, hv, ha]

-- coverage: 5.1.111 | purposeCha | For the listed anupravacanādi stems, cha alone replaces the purpose default.
theorem purposeCha (x : String) (hx : x ∈ anupravacanadi) (s b : Relation) (d : Referent) :
    purpose x .bare s b d = [.attach .cha] ↔ s = .nominative ∧ b = .genitive := by
  simp [purpose, tadAsya, hx]

-- coverage: 5.1.112 | precedingWord | Samāpana selects cha for a preceding pada, excluding a bare base and prefixed bahuc.
theorem precedingWord (p : Precedent) (s b : Relation) (d : Referent) :
    purpose "समापन" p s b d = [.attach .cha] ↔
      (s = .nominative ∧ b = .genitive) ∧ ∃ w, p = .pada w := by
  have h : "समापन" ∉ anupravacanadi := by decide
  cases p <;> simp [purpose, tadAsya, h]

-- coverage: 5.1.113 | thiefRestriction | Ekāgāra licenses the prescribed stem aikāgārika only for a thief in the purpose frame.
theorem thiefRestriction (s b : Relation) (d : Referent) :
    purpose "एकागार" .bare s b d = [.prescribedStem "ऐकागारिक"] ↔
      (s = .nominative ∧ b = .genitive) ∧ d = .thief := by
  have h : "एकागार" ∉ anupravacanadi := by decide
  simp [purpose, tadAsya, h]

example : purpose "इन्द्रमह" .bare .nominative .genitive .other = [.attach .than] ∧
    purpose "समापन" (.pada "व्याकरण") .nominative .genitive .other = [.attach .cha] ∧
    purpose "समापन" .bahuc .nominative .genitive .other ≠ [.attach .cha] ∧
    purpose "एकागार" .bare .nominative .genitive .mendicant = [] := by decide

theorem sharedFrame (x : String) (s b : Relation) (p : Reading) (v : Register)
    (prior : Precedent) (d : Referent) (h : s ≠ .nominative ∨ b ≠ .genitive) :
    timeOf x s b p v = [] ∧ purpose x prior s b d = [] := by
  rcases h with h | h <;> simp [timeOf, purpose, tadAsya, gate, h]

/-!
## Beginning and end, 5.1.114

The Nyāsa construes this as disappearance immediately after origination.
Use discrete event positions, with no intervening position. These are
ordinal positions, not a measurement in seconds. Only the samānakāla
substitution with ikaṭ is represented, omitting supplementary alternatives.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.114.htm
-/

def endpoints (x : String) (born gone : Nat) : List Plan :=
  gate (x = "समानकाल" ∧ gone = born + 1) [.replaceAndAttach "आकाल" .ikat]

-- coverage: 5.1.114 | immediateLoss | In the discrete endpoint reading samānakāla becomes ākāla with ikaṭ exactly for immediate disappearance.
theorem immediateLoss (x : String) (born gone : Nat) :
    endpoints x born gone = [.replaceAndAttach "आकाल" .ikat] ↔
      x = "समानकाल" ∧ born < gone ∧ ¬ ∃ t : Nat, born < t ∧ t < gone := by
  simp only [endpoints, gate_cons, and_true]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, by omega, ?_⟩
    rintro ⟨t, ht, ht'⟩
    omega
  · rintro ⟨hx, h, hn⟩
    have h' : ¬ born + 1 < gone := fun ht => hn ⟨born + 1, by omega, ht⟩
    exact ⟨hx, by omega⟩

/-!
## Action comparison, 5.1.115

The predicates are those associated with the two bearers in the analysis,
including an action inferred from the standard of comparison. Equal
normalized action keys model one sufficient form of similarity. The
quality and possession cases reflect the Kāśikā's counterexamples. Other
uses of vati, starting in 5.1.116, have a different domain.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.115.htm
-/

inductive Ground where
  | action (key : String) | quality (key : String) | possession (key : String)
  deriving DecidableEq, Repr

def comparison (source : Relation) (standard compared : Ground) : List Plan :=
  gate (source = .instrumental) <|
    match standard, compared with
    | .action a, .action b => gate (a = b) [.attach .vati]
    | _, _ => []

-- coverage: 5.1.115 | actionComparison | Instrumental comparison requires a shared action key for vati and excludes mere quality or possession.
theorem actionComparison (r : Relation) (a b : Ground) :
    comparison r a b = [.attach .vati] ↔
      r = .instrumental ∧ ∃ k, a = .action k ∧ b = .action k := by
  cases a <;> cases b <;> simp [comparison] <;> simp [eq_comm]

example : comparison .instrumental (.action "अध्ययन") (.action "अध्ययन") =
      [.attach .vati] ∧
    comparison .instrumental (.quality "स्थूल") (.quality "स्थूल") = [] ∧
    comparison .instrumental (.possession "गो") (.possession "गो") = [] ∧
    comparison .locative (.action "अध्ययन") (.action "अध्ययन") = [] := by decide

end Panini.Batch.B100
