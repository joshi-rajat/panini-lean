import Panini.IASTFinal

/-!
# Apatya stems, Aṣṭādhyāyī 4.1.111–130

The text is the pinned ashtadhyayi-com/data sūtrapāṭha. The interpretations,
examples and competing forms follow the Kāśikāvṛtti on 4.1.111–130, especially
the end of the gotra restriction at 112, the interaction of 113 and 121,
and the alternatives at 118–119, 127 and 129–130.
https://sa.wikisource.org/wiki/काशिका/चतुर्थोऽध्यायः/प्रथमः_पादः

See also the Bālamanoramā at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.115.htm
and https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.125.htm .
For 125 the latter explicitly distinguishes bhrauveya (with vuk) from
bhrāveya (without vuk). We follow its reading over the variant on Wikisource.

The meaning 'descendant' and the choice to form a derivative are given.
The output is a list of unaccented masculine stems in IAST. Ordering is
immaterial. An empty list means this fragment supplies no analysis.
The gaṇas and names are samples. A lexical analysis and intended lineage
are inputs. Each entry point covers only its stated base class. There is
no unrestricted precedence calculation, external sandhi, or inflection.
-/

namespace Panini.Batch.B069

/-! ## Shared stem formation

On these bases ai and au are single vowels. The first-vowel operation
uses the ordinary vṛddhi correspondences. The per-affix exponents include
only the outcomes needed here, in particular āyaṇa for bharga with phañ.
-/

def vowels : List Char → Nat
  | [] => 0
  | 'a' :: 'i' :: cs | 'a' :: 'u' :: cs => vowels cs + 1
  | c :: cs =>
    if "aāiīuūṛṝḷeo".toList.contains c then vowels cs + 1 else vowels cs

def strengthen : List Char → List Char
  | [] => []
  | 'a' :: 'i' :: cs => 'a' :: 'i' :: cs
  | 'a' :: 'u' :: cs => 'a' :: 'u' :: cs
  | 'a' :: cs | 'ā' :: cs => 'ā' :: cs
  | 'i' :: cs | 'ī' :: cs | 'e' :: cs => 'a' :: 'i' :: cs
  | 'u' :: cs | 'ū' :: cs | 'o' :: cs => 'a' :: 'u' :: cs
  | 'ṛ' :: cs | 'ṝ' :: cs => 'ā' :: 'r' :: cs
  | 'ḷ' :: cs => 'ā' :: 'l' :: cs
  | c :: cs => c :: strengthen cs

/-- For vowel-bearing bases in this inventory, a vṛddha base is unchanged
    by strengthening its first vowel. -/
def vrddha (s : String) : Bool := strengthen s.toList == s.toList

inductive Affix where
  | aN | iNj | phaNj | dhak | airak | dhrak | arak
  deriving DecidableEq

def exponent : Affix → String
  | .aN => "a"
  | .iNj => "i"
  | .phaNj => "āyaṇa"
  | .dhak => "eya"
  | .airak => "aira"
  | .dhrak => "era"
  | .arak => "āra"

/-- Local operations before the visible exponent. For ordinary vowel-final
    inputs we absorb final-vowel deletion here. Likewise kanīna loses final a.
    The two mātṛ outcomes include the r after the replacement. -/
inductive Edit where
  | ordinary | kanina | vuk | inang | ut | simpleR
  deriving DecidableEq

def prepare (s : String) : Edit → String
  | .ordinary => String.mk s.toList.dropLast
  | .kanina => String.mk "kanīna".toList.dropLast
  | .vuk => s ++ "v"
  | .inang => String.mk s.toList.dropLast ++ "in"
  | .ut => String.mk s.toList.dropLast ++ "ur"
  | .simpleR => String.mk s.toList.dropLast ++ "r"

structure Plan where
  affix : Affix
  edit : Edit := .ordinary
  deriving DecidableEq

def plain (a : Affix) : Plan := { affix := a }

def render (s : String) (p : Plan) : String :=
  String.mk (strengthen (prepare s p.edit).toList) ++ exponent p.affix

def forms (s : String) (plans : List Plan) : List String := plans.map (render s)

/-! ## 111, 117, 124

The lineage of the descendant is independent of the source name. The
masculine śuṅga reading of 117 is used. The fallback is iñ (4.1.95).
The Boolean records whether the requested descent has gotra status.
-/

inductive Ancestor where
  | bharga | vikarna | shunga | chagala | kushitaka
  deriving DecidableEq

def spelling : Ancestor → String
  | .bharga => "bharga"
  | .vikarna => "vikarṇa"
  | .shunga => "śuṅga"
  | .chagala => "chagala"
  | .kushitaka => "kuṣītaka"

inductive Lineage where
  | traigarta | vatsa | bharadvaja | atri | kashyapa | other
  deriving DecidableEq

def byLineage (a : Ancestor) (l : Lineage) (gotra : Bool) : Affix :=
  match a, l with
  | .bharga, .traigarta => if gotra then .phaNj else .iNj
  | .vikarna, .vatsa | .shunga, .bharadvaja | .chagala, .atri => .aN
  | .vikarna, .kashyapa | .kushitaka, .kashyapa => .dhak
  | _, _ => .iNj

def lineageStem (a : Ancestor) (l : Lineage) (gotra : Bool) : String :=
  render (spelling a) (plain (byLineage a l gotra))

-- coverage: 4.1.111 | bhargaGotra | Both Traigarta lineage and gotra status are required for the phañ form of bharga in the finite lineage inventory.
theorem bhargaGotra (l : Lineage) (g : Bool) :
    lineageStem .bharga l g =
      (if l = .traigarta ∧ g = true then "bhārgāyaṇa" else "bhārgi") := by
  cases l <;> cases g <;> decide

-- coverage: 4.1.117 | orderedLineages | Exactly the three ordered ancestor and lineage pairs take aṇ in the five-ancestor model, with masculine śuṅga.
theorem orderedLineages (a : Ancestor) (l : Lineage) (g : Bool) :
    byLineage a l g = .aN ↔
      (a = .vikarna ∧ l = .vatsa) ∨ (a = .shunga ∧ l = .bharadvaja) ∨
      (a = .chagala ∧ l = .atri) := by
  cases a <;> cases l <;> cases g <;> decide

theorem orderedExamples (g : Bool) :
    lineageStem .vikarna .vatsa g = "vaikarṇa" ∧
    lineageStem .shunga .bharadvaja g = "śauṅga" ∧
    lineageStem .chagala .atri g = "chāgala" ∧
    lineageStem .shunga .atri g = "śauṅgi" ∧
    lineageStem .chagala .vatsa g = "chāgali" := by
  cases g <;> decide

-- coverage: 4.1.124 | kashyapaLineage | Only vikarṇa and kuṣītaka in Kaśyapa descent take ḍhak in this lineage model.
theorem kashyapaLineage (a : Ancestor) (l : Lineage) (g : Bool) :
    byLineage a l g = .dhak ↔
      (a = .vikarna ∨ a = .kushitaka) ∧ l = .kashyapa := by
  cases a <;> cases l <;> cases g <;> decide

theorem vikarnaAlternation (g : Bool) :
    lineageStem .vikarna .kashyapa g = "vaikarṇeya" ∧
    lineageStem .vikarna .vatsa g = "vaikarṇa" ∧
    lineageStem .vikarna .other g = "vaikarṇi" ∧
    lineageStem .kushitaka .kashyapa g = "kauṣītakeya" ∧
    lineageStem .kushitaka .other g = "kauṣītaki" := by
  cases g <;> decide

/-! ## 115

Only the mother sense of mātṛ is admitted. The first member is in its
compound spelling. This computes the aṇ branch, including a control with
su, leaving out unrelated alternatives from open lexical classes.
-/

inductive FirstMember where
  | two | six | sam | bhadra | su
  deriving DecidableEq

def firstPart : FirstMember → String
  | .two => "dvi"
  | .six => "ṣaṇ"
  | .sam => "sam"
  | .bhadra => "bhadra"
  | .su => "su"

def motherStem (m : FirstMember) : String :=
  let change := match m with
    | .two | .six | .sam | .bhadra => Edit.ut
    | .su => Edit.simpleR
  render (firstPart m ++ "mātṛ") ⟨.aN, change⟩

-- coverage: 4.1.115 | motherCompound | Two numeral compounds, sam and bhadra give mātura with aṇ, while su gives mātra.
theorem motherCompound :
    motherStem .two = "dvaimātura" ∧ motherStem .six = "ṣāṇmātura" ∧
    motherStem .sam = "sāmmātura" ∧ motherStem .bhadra = "bhādramātura" ∧
    motherStem .su = "saumātra" := by decide

/-! ## 113, 120–121 and the lexical exceptions to the feminine default

The caller distinguishes the referent, whether the word is used as a
proper name, and whether a feminine suffix such as ṭāp is present. In this
layer 121 blocks the name rule 113 at two vowels. The lexical exceptions
are applied separately below so one can test the effect of each override.
-/

inductive Referent where
  | river | woman | other
  deriving DecidableEq

def feminineDefault (s : String) (r : Referent) (named marked : Bool) : List Plan :=
  if marked then
    if vowels s.toList = 2 then [plain .dhak]
    else if named = true ∧ (r = .river ∨ r = .woman) ∧ vrddha s = false then
      [plain .aN]
    else [plain .dhak]
  else []

-- coverage: 4.1.113 | nameException | In the feminine default layer aṇ requires a non-vṛddha river or woman proper name and is blocked at exactly two vowels.
theorem nameException (s : String) (r : Referent) (named marked : Bool) :
    feminineDefault s r named marked = [plain .aN] ↔
      marked = true ∧ vowels s.toList ≠ 2 ∧ named = true ∧
        (r = .river ∨ r = .woman) ∧ vrddha s = false := by
  cases marked <;> by_cases h : vowels s.data = 2 <;>
    simp [feminineDefault, h, plain]

-- coverage: 4.1.120 | feminineMarker | At the default layer an unnamed feminine-affix base takes ḍhak while semantic femininity alone never activates this layer.
theorem feminineMarker (s : String) (r : Referent) (named : Bool) :
    feminineDefault s r false true = [plain .dhak] ∧
    feminineDefault s r named false = [] := by
  simp [feminineDefault]

-- coverage: 4.1.121 | twoVowelOverride | Any marked base of two vowels at this layer takes ḍhak even as a proper name of a woman or river.
theorem twoVowelOverride (s : String) (r : Referent) (named : Bool)
    (h : vowels s.toList = 2) :
    feminineDefault s r named true = [plain .dhak] := by
  unfold feminineDefault
  rw [if_pos rfl, if_pos h]

def defaultForms (s : String) (r : Referent) (named : Bool) : List String :=
  forms s (feminineDefault s r named true)

theorem feminineExamples :
    defaultForms "yamunā" .river true = ["yāmuna"] ∧
    defaultForms "śikṣitā" .woman true = ["śaikṣita"] ∧
    defaultForms "vāsavadattā" .woman true = ["vāsavadatteya"] ∧
    defaultForms "suparṇā" .other true = ["sauparṇeya"] ∧
    defaultForms "śobhanā" .woman false = ["śaubhaneya"] ∧
    defaultForms "dattā" .woman true = ["dātteya"] := by decide

/-- A small set of feminine-affix stems. Kulaṭā has the ordinary reading
    of 127, excluding the separately treated kṣudrā reading of 131.
    Only the masculine derivative of caṭakā is requested. For 126 we take
    simple bases without compound-specific double strengthening. -/
def femininePlans (s : String) (r : Referent) (named : Bool) : List Plan :=
  let regular := feminineDefault s r named true
  if s == "kanyā" then [⟨.aN, .kanina⟩]
  else if s == "pīlā" then plain .aN :: regular
  else if ["kalyāṇī", "bandhakī", "jaratī"].contains s then [⟨.dhak, .inang⟩]
  else if s == "kulaṭā" then [⟨.dhak, .inang⟩, plain .dhak]
  else if s == "caṭakā" then [plain .airak]
  else regular

def feminineForms (s : String) (r : Referent) (named : Bool) : List String :=
  forms s (femininePlans s r named)

-- coverage: 4.1.116 | kanyaSubstitution | Kanyā receives kanīna and aṇ together, displacing the ordinary ḍhak analysis.
theorem kanyaSubstitution :
    feminineDefault "kanyā" .woman false true = [plain .dhak] ∧
    femininePlans "kanyā" .woman false = [⟨.aN, .kanina⟩] ∧
    feminineForms "kanyā" .woman false = ["kānīna"] := by decide

-- coverage: 4.1.118 | pilaChoice | Pīlā retains the two-vowel ḍhak form and also permits aṇ, unlike the control Dattā.
theorem pilaChoice :
    defaultForms "pīlā" .woman true = ["paileya"] ∧
    feminineForms "pīlā" .woman true = ["paila", "paileya"] ∧
    feminineForms "dattā" .woman true = ["dātteya"] := by decide

-- coverage: 4.1.126 | inangReplacement | The kalyāṇī, bandhakī and jaratī sample replaces the final vowel with in before eya.
theorem inangReplacement :
    feminineForms "kalyāṇī" .woman false = ["kālyāṇineya"] ∧
    feminineForms "bandhakī" .woman false = ["bāndhakineya"] ∧
    feminineForms "jaratī" .woman false = ["jāratineya"] ∧
    defaultForms "kalyāṇī" .woman false = ["kālyāṇeya"] := by decide

-- coverage: 4.1.127 | kulataChoice | On the non-kṣudrā reading of kulaṭā the choice concerns inaṅ, both branches keep ḍhak.
theorem kulataChoice :
    (femininePlans "kulaṭā" .woman false).map Plan.affix = [.dhak, .dhak] ∧
    feminineForms "kulaṭā" .woman false = ["kaulaṭineya", "kaulaṭeya"] := by
  decide

-- coverage: 4.1.128 | catakaOverride | Masculine descent from feminine caṭakā takes airak in place of the baseline ḍhak.
theorem catakaOverride :
    feminineDefault "caṭakā" .other false true = [plain .dhak] ∧
    femininePlans "caṭakā" .other false = [plain .airak] ∧
    feminineForms "caṭakā" .other false = ["cāṭakaira"] := by decide

/-! ## 112, 114, 119, 122–123, 125, 129–130

This layer concerns general apatya formation for a selection of names,
without the specialised lineage conditions above. The iñ status must come
from the preceding analysis. A base formed with iñ is passed on to rules
outside this layer, e.g. 4.1.101. For Gaṅgā only the two analyses in this
batch are returned. The phiñ alternative mentioned under 112 is external.
-/

def shortI (s : String) (fromInj : Bool) : Bool :=
  IASTFinal.matchesEnd s 'i' && vowels s.toList == 2 && !fromInj

theorem shortIConditions (s : String) (fromInj : Bool) :
    shortI s fromInj = true ↔
      IASTFinal.Ending s 'i' ∧ vowels s.toList = 2 ∧ fromInj = false := by
  simp [shortI, IASTFinal.exact, and_assoc]

/-- A lexical diphthong ends in the letter i but cannot supply short i. -/
theorem finalAi (p : String) (fromInj : Bool) :
    shortI (p ++ "ai") fromInj = false := by
  simp [shortI,(IASTFinal.diphthongs p).1]

def shivadi : List String := ["śiva", "caṇḍa", "gaṅgā"]

/-- Vasiṣṭha and Atri are ṛṣis. Śvaphalka, Vasudeva and Nakula represent
    the Andhaka, Vṛṣṇi and Kuru lineages respectively. -/
def sageAndClans : List String :=
  ["vasiṣṭha", "atri", "śvaphalka", "vasudeva", "nakula"]

def shubhradi : List String := ["śubhra", "viṣṭapura", "gaṅgā", "godhā"]

def lexicalChoices (s : String) : List Plan :=
  let an := if shivadi.contains s || sageAndClans.contains s then [plain .aN] else []
  let dhak := if shubhradi.contains s then [plain .dhak] else []
  an ++ dhak

/-- The unmarked fallback here is for the attested short-a and short-i
    bases of this sample, e.g. dakṣa and marīci. -/
def fallback (s : String) : Plan :=
  plain (if s.toList.getLast? == some 'a' then .iNj else .aN)

/-- Additional analyses beyond the gaṇa lists. The northern ārak is
    counted as an alternative, without a restriction on speakers, following
    the Kāśikā on 130. -/
def additional (s : String) : List Plan :=
  if s == "godhā" then [plain .dhrak, plain .arak] else []

def namePlans (s : String) (fromInj : Bool) : List Plan :=
  if shortI s fromInj then [plain .dhak]
  else if fromInj then []
  else if s == "maṇḍūka" then [plain .dhak, plain .aN, fallback s]
  else if s == "bhrū" then [⟨.dhak, .vuk⟩]
  else
    let choices := lexicalChoices s ++ additional s
    if choices.isEmpty then [fallback s] else choices

def nameForms (s : String) : List String := forms s (namePlans s false)

-- coverage: 4.1.122 | shortIResult | A disyllabic short-i base without prior iñ takes ḍhak before the lexical class checks and yields a strengthened stem with eya.
theorem shortIResult (s : String) (fromInj : Bool)
    (hi : IASTFinal.Ending s 'i') (hn : vowels s.toList = 2)
    (hd : fromInj = false) :
    namePlans s fromInj = [plain .dhak] ∧
    forms s (namePlans s fromInj) =
      [String.mk (strengthen s.toList.dropLast) ++ "eya"] := by
  have h := (shortIConditions s fromInj).mpr ⟨hi, hn, hd⟩
  rw [namePlans, if_pos h]
  exact ⟨rfl, rfl⟩

theorem priorInjExcluded (s : String) : namePlans s true = [] := by
  simp [namePlans, shortI]

-- coverage: 4.1.112 | shivaExamples | The śivādi sample overrides ordinary iñ and retains the concurrent śubhrādi analysis of Gaṅgā.
theorem shivaExamples :
    fallback "śiva" = plain .iNj ∧
    nameForms "śiva" = ["śaiva"] ∧
    nameForms "caṇḍa" = ["cāṇḍa"] ∧
    nameForms "gaṅgā" = ["gāṅga", "gāṅgeya"] ∧
    nameForms "dakṣa" = ["dākṣi"] := by decide

-- coverage: 4.1.114 | sageAndClanExamples | One aṇ example per class, with disyllabic Atri instead receiving ḍhak under 122.
theorem sageAndClanExamples :
    nameForms "vasiṣṭha" = ["vāsiṣṭha"] ∧
    nameForms "śvaphalka" = ["śvāphalka"] ∧
    nameForms "vasudeva" = ["vāsudeva"] ∧
    nameForms "nakula" = ["nākula"] ∧
    lexicalChoices "atri" = [plain .aN] ∧
    nameForms "atri" = ["ātreya"] := by decide

-- coverage: 4.1.119 | mandukaForms | Maṇḍūka allows ḍhak and aṇ in addition to its regular a-final iñ.
theorem mandukaForms :
    namePlans "maṇḍūka" false = [plain .dhak, plain .aN, plain .iNj] ∧
    nameForms "maṇḍūka" = ["māṇḍūkeya", "māṇḍūka", "māṇḍūki"] := by decide

theorem shortIExamples :
    nameForms "nidhi" = ["naidheya"] ∧
    nameForms "marīci" = ["mārīca"] ∧
    shortI "dākṣi" true = false ∧ namePlans "dākṣi" true = [] ∧
    shortI "nadī" false = false ∧ shortI "dakṣa" false = false := by decide

-- coverage: 4.1.123 | shubhraExamples | The śubhrādi sample gives ḍhak on two a-final bases and on godhā, overriding ordinary iñ for the first two.
theorem shubhraExamples :
    fallback "śubhra" = plain .iNj ∧ fallback "viṣṭapura" = plain .iNj ∧
    nameForms "śubhra" = ["śaubhreya"] ∧
    nameForms "viṣṭapura" = ["vaiṣṭapureya"] ∧
    forms "godhā" (lexicalChoices "godhā") = ["gaudheya"] := by decide

-- coverage: 4.1.125 | bhruAugment | Bhrū receives vuk with ḍhak before first-vowel strengthening, following the Bālamanoramā reading.
theorem bhruAugment :
    namePlans "bhrū" false = [⟨.dhak, .vuk⟩] ∧
    prepare "bhrū" .vuk = "bhrūv" ∧
    nameForms "bhrū" = ["bhrauveya"] ∧
    "bhrāveya" ∉ nameForms "bhrū" := by decide

-- coverage: 4.1.129 | godhaCoexistence | Godhā retains śubhrādi ḍhak alongside ḍhrak and the additional ārak analysis.
theorem godhaCoexistence :
    namePlans "godhā" false = [plain .dhak, plain .dhrak, plain .arak] ∧
    nameForms "godhā" = ["gaudheya", "gaudhera", "gaudhāra"] := by decide

-- coverage: 4.1.130 | northernAlternative | In this supplement ārak is available exactly for godhā and never displaces ḍhrak.
theorem northernAlternative (s : String) :
    (plain .arak ∈ additional s ↔ s = "godhā") ∧
    (plain .arak ∈ additional s → plain .dhrak ∈ additional s) := by
  by_cases h : s = "godhā" <;> simp [additional, h]

end Panini.Batch.B069
