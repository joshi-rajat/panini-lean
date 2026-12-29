import Std

/-!
# Aṣṭādhyāyī 3.3.64–83 · Selected nominal stems

This module works in the nominal environments of 3.3.18–19, with the ap
heading of 3.3.57. Inputs already distinguish the intended meanings and
the immediately preceding member. Outputs record the affix and a stem in
IAST, before case endings. An empty list means this fragment is silent.
An ordered pair of outputs gives alternatives without ranking them.

Sources are the Kāśikāvṛtti on the respective rules, including its contrast
examples, and the Padamañjarī on 3.3.79 for optional lengthening with ap.

* https://www.ashtadhyayi.com/kashika/12?scroll=kashika-33064
* https://www.ashtadhyayi.com/padamanjari/12?scroll=padamanjari-33079
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.65.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.76.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.79.htm

The frames below express net consonant outcomes for these roots. Affix
markers, accent, the general phonological derivations, external sandhi,
gender and competing formations elsewhere in the grammar are out of scope.
-/

namespace Panini.Batch.B052

inductive Affix where
  | ap | ghanj | ka
  deriving DecidableEq, Repr

structure Nominal where
  affix : Affix
  stem : String
  deriving DecidableEq, Repr

/-- Consonants surrounding the variable medial vowel. -/
structure Frame where
  onset : String
  coda : String

/-- The two marked long ap forms must stay distinct from ghañ. -/
inductive Route where
  | ap | longAp | ghanj | ka
  deriving DecidableEq, Repr

def Route.affix : Route → Affix
  | .ap | .longAp => .ap
  | .ghanj => .ghanj
  | .ka => .ka

def Route.medial : Route → String
  | .ap => "a"
  | .longAp | .ghanj => "ā"
  | .ka => ""

def realize (left : String) (frame : Frame) (r : Route) : Nominal :=
  ⟨r.affix, left ++ frame.onset ++ r.medial ++ frame.coda ++ "a"⟩

def forms (left : String) (frame : Route → Frame) (rs : List Route) : List Nominal :=
  rs.map fun r => realize left (frame r) r

/-- Branch choice, including affix multiplicity, survives realization. -/
theorem affixes_of_forms (left : String) (frame : Route → Frame) (rs : List Route) :
    (forms left frame rs).map Nominal.affix = rs.map Route.affix := by
  induction rs with
  | nil => rfl
  | cons r rs ih => exact congrArg (List.cons r.affix) ih

/-- Left members take the spelling they have at the stem boundary. -/
inductive Preverb where
  | bare | ni | pra | ati | sam | ud | abhi | upa | vi | aa | apa
  deriving DecidableEq, Repr

def Preverb.text : Preverb → String
  | .bare => ""
  | .ni => "ni"
  | .pra => "pra"
  | .ati => "ati"
  | .sam => "sam"
  | .ud => "ud"
  | .abhi => "abhi"
  | .upa => "upa"
  | .vi => "vi"
  | .aa => "ā"
  | .apa => "apa"

/-! ## Optional ap, then obligatory ap in restricted environments -/

inductive SoundRoot where
  | gad | nad | paTh | svan | kvan
  deriving DecidableEq, Repr

def SoundRoot.frame : SoundRoot → Frame
  | .gad => ⟨"g", "d"⟩
  | .nad => ⟨"n", "d"⟩
  | .paTh => ⟨"p", "ṭh"⟩
  | .svan => ⟨"sv", "n"⟩
  | .kvan => ⟨"kv", "ṇ"⟩

/-- For the four roots of 3.3.64 we leave non-ni cases to other rules,
including unprefixed svan in 3.3.62. The vīṇā context extends the option
for kvaṇ to other prefixes, as in the Kāśikā and Nyāsa on 3.3.65. -/
def sounds (root : SoundRoot) (p : Preverb) (vina : Bool) : List Nominal :=
  let rs :=
    if p == .ni then [Route.ap, .ghanj]
    else if root == .kvan then
      if p == .bare || vina then [.ap, .ghanj] else [.ghanj]
    else []
  forms p.text (fun _ => root.frame) rs

-- coverage: 3.3.64 | niAlternations | Four ni-prefixed roots have short ap and long ghañ stems in the sound and recitation examples.
theorem niAlternations (v : Bool) :
    sounds .gad .ni v = [⟨.ap, "nigada"⟩, ⟨.ghanj, "nigāda"⟩] ∧
    sounds .nad .ni v = [⟨.ap, "ninada"⟩, ⟨.ghanj, "nināda"⟩] ∧
    sounds .paTh .ni v = [⟨.ap, "nipaṭha"⟩, ⟨.ghanj, "nipāṭha"⟩] ∧
    sounds .svan .ni v = [⟨.ap, "nisvana"⟩, ⟨.ghanj, "nisvāna"⟩] := by
  cases v <;> decide

theorem niRequired (root : SoundRoot) (p : Preverb) (v : Bool) (h : root ≠ .kvan) :
    sounds root p v ≠ [] ↔ p = .ni := by
  by_cases hp : p = .ni
  · subst p
    simp [sounds, forms]
  · simp [sounds, hp, h, forms]

-- coverage: 3.3.65 | kvanOption | The optional short kvaṇa stem occurs bare, with ni or in a vīṇā context among the modeled preverbs.
theorem kvanOption (p : Preverb) (v : Bool) :
    (sounds .kvan p v = [⟨.ap, p.text ++ "kvaṇa"⟩, ⟨.ghanj, p.text ++ "kvāṇa"⟩]) ↔
      p = .bare ∨ p = .ni ∨ v = true := by
  cases p <;> cases v <;> decide

theorem kvanContrast :
    sounds .kvan .ati false = [⟨.ghanj, "atikvāṇa"⟩] ∧
    sounds .kvan .pra true = [⟨.ap, "prakvaṇa"⟩, ⟨.ghanj, "prakvāṇa"⟩] := by
  decide

/-- The first member specifies the goods being measured. -/
def pan (goods : String) (measure : Bool) : List Nominal :=
  forms goods (fun _ => ⟨"p", "ṇ"⟩) (if measure then [.ap] else [.ghanj])

-- coverage: 3.3.66 | measureUnique | A measured bundle has only paṇa in the ap versus ghañ comparison.
theorem measureUnique (goods : String) :
    pan goods true = [⟨.ap, goods ++ "paṇa"⟩] ∧
    pan "" false = [⟨.ghanj, "pāṇa"⟩] := by
  simp [pan, forms, realize, Route.affix, Route.medial, String.append_assoc]
  <;> decide

/-- A nominal compound member such as vidyā does not count as a preverb. -/
inductive MadLeft where
  | nominal (member : String)
  | pra | sam | ud
  deriving DecidableEq, Repr

def mad (l : MadLeft) (joy : Bool) : Nominal :=
  let left := match l with
    | .nominal member => member
    | .pra => "pra"
    | .sam => "sam"
    | .ud => "un"
  let r := match l with
    | .nominal _ => Route.ap
    | .pra | .sam => if joy then .ap else .ghanj
    | .ud => .ghanj
  realize left ⟨"m", "d"⟩ r

-- coverage: 3.3.67 | unprefixedMad | Unprefixed mad keeps short a after a nominal compound member, contrasting with ud.
theorem unprefixedMad (member : String) (joy : Bool) :
    mad (.nominal member) joy = ⟨.ap, member ++ "mada"⟩ ∧
    mad .ud false = ⟨.ghanj, "unmāda"⟩ := by
  simp [mad, realize, Route.medial, Route.affix, String.append_assoc]
  <;> decide

-- coverage: 3.3.68 | joyLexemes | The conventional pra and sam joy forms use short a, with long counterparts outside that reading.
theorem joyLexemes (joy : Bool) :
    (mad .pra joy = ⟨.ap, "pramada"⟩ ∧ mad .sam joy = ⟨.ap, "sammada"⟩ ↔ joy = true) ∧
    (mad .pra joy = ⟨.ghanj, "pramāda"⟩ ∧ mad .sam joy = ⟨.ghanj, "sammāda"⟩ ↔ joy = false) := by
  cases joy <;> decide

/-- Herding with sam refers to an aggregate, with ud to driving. -/
def aj (p : Preverb) (livestock : Bool) : List Nominal :=
  if p == .sam || p == .ud then
    forms p.text (fun _ => ⟨"", "j"⟩) (if livestock then [.ap] else [.ghanj])
  else []

-- coverage: 3.3.69 | animalAj | sam and ud select ap with aj for livestock, contrasted with the non-animal ghañ examples.
theorem animalAj (p : Preverb) (animals : Bool) :
    (⟨.ap, p.text ++ "aja"⟩ ∈ aj p animals ↔ (p = .sam ∨ p = .ud) ∧ animals = true) ∧
    (⟨.ghanj, p.text ++ "āja"⟩ ∈ aj p animals ↔ (p = .sam ∨ p = .ud) ∧ animals = false) := by
  cases p <;> cases animals <;> decide

/-- The Kāśikā's grah analysis, leaving aside the alternative root glah. -/
def grah (diceStake : Bool) : Nominal :=
  realize "" ⟨"g" ++ (if diceStake then "l" else "r"), "h"⟩ .ap

-- coverage: 3.3.70 | diceLiquid | The stake at dice changes r to l in grah while preserving ap in both readings.
theorem diceLiquid (stake : Bool) :
    (grah stake).affix = .ap ∧ ((grah stake).stem = "glaha" ↔ stake = true) ∧
    ((grah stake).stem = "graha" ↔ stake = false) := by
  cases stake <;> decide

/-- The Kāśikā's upa + sṛ example concerns a bull's approach to a cow
for first conception. The preceding count concerns conceptions of that cow. -/
def upaSr (prior : Nat) (forConception : Bool) : List Nominal :=
  if prior == 0 && forConception then forms "upa" (fun _ => ⟨"s", "r"⟩) [.ap]
  else []

-- coverage: 3.3.71 | firstConception | In the cattle example this rule supplies upasara only for an approach aimed at first conception.
theorem firstConception (prior : Nat) (aim : Bool) :
    ⟨.ap, "upasara"⟩ ∈ upaSr prior aim ↔ prior = 0 ∧ aim = true := by
  cases prior <;> cases aim <;> simp [upaSr] <;> decide

/-! ## Hve, the root of hvayati

The h–v frame represents the contracted and graded outcome of
samprasāraṇa, as against unsimplified hv–y. The exceptional long ap route
retains that h–v frame. Only action readings are sampled with ni etc.
The two specific locative senses under ā are separate inputs.
-/

inductive CallUse where
  | action | battle | wateringPlace | otherNamedRole
  deriving DecidableEq, Repr

def callRoutes : Preverb → CallUse → List Route
  | .ni, .action | .abhi, .action | .upa, .action | .vi, .action => [.ap]
  | .aa, .battle => [.ap]
  | .aa, .wateringPlace => [.longAp]
  | .bare, .action => [.ap]
  | .aa, .action | .pra, .action => [.ghanj]
  | _, _ => []

def callFrame : Route → Frame
  | .ghanj => ⟨"hv", "y"⟩
  | _ => ⟨"h", "v"⟩

def hve (p : Preverb) (use : CallUse) : List Nominal :=
  forms p.text callFrame (callRoutes p use)

-- coverage: 3.3.72 | prefixedCalls | For prefixed action nouns ni, abhi, upa and vi yield the contracted hava outcome with ap.
theorem prefixedCalls (p : Preverb) :
    p ≠ .bare →
    (hve p .action = [⟨.ap, p.text ++ "hava"⟩] ↔
      p = .ni ∨ p = .abhi ∨ p = .upa ∨ p = .vi) := by
  cases p <;> decide

theorem praCallContrast :
    hve .pra .action = [⟨.ghanj, "prahvāya"⟩] := by decide

-- coverage: 3.3.73 | battleCall | With ā the battle sense yields āhava, contrasting with the action noun āhvāya.
theorem battleCall (s : CallUse) :
    (hve .aa s = [⟨.ap, "āhava"⟩] ↔ s = .battle) ∧
    hve .aa .action = [⟨.ghanj, "āhvāya"⟩] := by
  cases s <;> decide

-- coverage: 3.3.74 | troughCall | The ā-prefixed watering-place noun retains ap and lengthens the medial vowel to produce āhāva.
theorem troughCall (s : CallUse) :
    (hve .aa s = [⟨.ap, "āhāva"⟩] ↔ s = .wateringPlace) ∧
    (hve .aa .battle).map Nominal.affix = (hve .aa .wateringPlace).map Nominal.affix ∧
    (hve .aa .battle).map Nominal.stem ≠ (hve .aa .wateringPlace).map Nominal.stem := by
  cases s <;> decide

-- coverage: 3.3.75 | bareCall | Unprefixed hava requires the action reading and excludes the separate named-role input.
theorem bareCall (p : Preverb) (s : CallUse) :
    hve p s = [⟨.ap, "hava"⟩] ↔ p = .bare ∧ s = .action := by
  cases p <;> cases s <;> decide

/-! ## Han and the distribution of vadh, ghāt, ghan and ghn

The examples use the main dental-n readings for antar and dru.
The lexicalized region is the one named by the Kāśikā among the Vāhīkas.
The house part is the outer entrance chamber, and the wooden support
holds another piece of wood while it is hewn. For aṅga, the Kāśikā
specifically gives hand and foot. The ordinary action is the contrasting
ghāta reading, and bare han additionally permits vadha there.
-/

inductive HanLeft where
  | bare | abhra | dadhi | antar | pra | ud | apa | ayas | vi | dru | stamba
  deriving DecidableEq, Repr

def HanLeft.text : HanLeft → String
  | .bare => ""
  | .abhra => "abhra"
  | .dadhi => "dadhi"
  | .antar => "antar"
  | .pra => "pra"
  | .ud => "ud"
  | .apa => "apa"
  | .ayas => "ayo"
  | .vi => "vi"
  | .dru => "dru"
  | .stamba => "stamba"

inductive HanUse where
  | action | otherNamedRole | hardness | region | entrance | woodSupport
  | hand | foot | otherLimb | instrument
  deriving DecidableEq, Repr

def hanRoutes : HanLeft → HanUse → List Route
  | .bare, .action => [.ap, .ghanj]
  | .abhra, .hardness | .dadhi, .hardness => [.ap]
  | .antar, .region => [.ap]
  | .pra, .entrance => [.ap, .longAp]
  | .ud, .woodSupport => [.ap]
  | .apa, .hand | .apa, .foot => [.ap]
  | .ayas, .instrument | .vi, .instrument | .dru, .instrument => [.ap]
  | .stamba, .instrument => [.ka, .ap]
  | .bare, .otherNamedRole | .pra, .action | .vi, .action | .antar, .action
  | .ud, .action | .apa, .action | .stamba, .action => [.ghanj]
  | _, _ => []

/-- The affix and environment jointly determine the substitute. In
particular, ghañ after bare han has no vadh substitution even when both
affixes are available. The ka form uses the zero medial grade. -/
def hanFrame : HanLeft → Route → Frame
  | _, .ghanj => ⟨"gh", "t"⟩
  | .bare, .ap => ⟨"v", "dh"⟩
  | .pra, .ap | .pra, .longAp => ⟨"gh", "ṇ"⟩
  | _, _ => ⟨"gh", "n"⟩

def han (l : HanLeft) (s : HanUse) : List Nominal :=
  forms l.text (hanFrame l) (hanRoutes l s)

-- coverage: 3.3.76 | killingAlternatives | The unprefixed action allows vadha by ap alongside ghāta by ghañ, with prefixed and non-action contrasts.
theorem killingAlternatives :
    han .bare .action = [⟨.ap, "vadha"⟩, ⟨.ghanj, "ghāta"⟩] ∧
    han .bare .otherNamedRole = [⟨.ghanj, "ghāta"⟩] ∧
    han .pra .action = [⟨.ghanj, "praghāta"⟩] ∧
    han .vi .action = [⟨.ghanj, "vighāta"⟩] := by
  decide

-- coverage: 3.3.77 | hardnessCompounds | The cloud and curd compounds give ghana with ap when the intended property is hardness.
theorem hardnessCompounds (s : HanUse) :
    (han .abhra s = [⟨.ap, "abhraghana"⟩] ↔ s = .hardness) ∧
    (han .dadhi s = [⟨.ap, "dadhighana"⟩] ↔ s = .hardness) := by
  cases s <;> decide

-- coverage: 3.3.78 | regionContrast | The regional name antarghana with dental n contrasts with ordinary antarghāta.
theorem regionContrast (s : HanUse) :
    (han .antar s = [⟨.ap, "antarghana"⟩] ↔ s = .region) ∧
    han .antar .action = [⟨.ghanj, "antarghāta"⟩] := by
  cases s <;> decide

-- coverage: 3.3.79 | entrancePair | For the outer entrance pra plus han permits two retroflex stems, short and long, contrasting with praghāta.
theorem entrancePair (s : HanUse) :
    (han .pra s = [⟨.ap, "praghaṇa"⟩, ⟨.ap, "praghāṇa"⟩] ↔ s = .entrance) ∧
    han .pra .action = [⟨.ghanj, "praghāta"⟩] := by
  cases s <;> decide

-- coverage: 3.3.80 | supportContrast | The wooden work support gives udghana, distinct from the action udghāta.
theorem supportContrast (s : HanUse) :
    (han .ud s = [⟨.ap, "udghana"⟩] ↔ s = .woodSupport) ∧
    han .ud .action = [⟨.ghanj, "udghāta"⟩] := by
  cases s <;> decide

-- coverage: 3.3.81 | limbContrast | The limited aṅga reading gives apaghana for hand and foot, excluding other limbs.
theorem limbContrast (s : HanUse) :
    (han .apa s = [⟨.ap, "apaghana"⟩] ↔ s = .hand ∨ s = .foot) ∧
    han .apa .action = [⟨.ghanj, "apaghāta"⟩] := by
  cases s <;> decide

-- coverage: 3.3.82 | soleInstrument | Ayas, vi and dru give the single instrumental ap outcome with dental-n ghana in the sampled set.
theorem soleInstrument (l : HanLeft) :
    han l .instrument = [⟨.ap, l.text ++ "ghana"⟩] ↔
      l = .ayas ∨ l = .vi ∨ l = .dru := by
  cases l <;> decide

theorem namedInstruments :
    han .ayas .instrument = [⟨.ap, "ayoghana"⟩] ∧
    han .vi .instrument = [⟨.ap, "vighana"⟩] ∧
    han .dru .instrument = [⟨.ap, "drughana"⟩] := by decide

-- coverage: 3.3.83 | stambaInstruments | Instrumental stamba allows ka with ghna as well as ap with ghana, unlike action stambaghāta.
theorem stambaInstruments (s : HanUse) :
    (han .stamba s = [⟨.ka, "stambaghna"⟩, ⟨.ap, "stambaghana"⟩] ↔ s = .instrument) ∧
    han .stamba .action = [⟨.ghanj, "stambaghāta"⟩] := by
  cases s <;> decide

/-- Across all preceding members and senses, ka is added only at the
intersection of the instrumental restriction and the stamba restriction. -/
theorem kaOnlyForStamba (l : HanLeft) (s : HanUse) :
    .ka ∈ (han l s).map Nominal.affix ↔ l = .stamba ∧ s = .instrument := by
  unfold han
  rw [affixes_of_forms]
  cases l <;> cases s <;> decide

end Panini.Batch.B052
