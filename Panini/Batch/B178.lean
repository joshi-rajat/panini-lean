import Std

/-!
# Local changes to an aṅga before a suffix, 7.4.24–43

Numbering follows the [pinned sūtrapāṭha](https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt).
The analyses, exceptions and contrastive examples below follow the
[Kāśikāvṛtti, 7.4.24–43](https://sa.wikisource.org/wiki/काशिका/सप्तमोऽध्यायः/चतुर्थः_पादः)
and [its parallel text](https://ashtadhyayi.com/kashika/29).

We start with an already selected affix and an analyzed stem in IAST.
We compute the segment before the suffix. Additional material in examples
is supplied to display that segment in context. No analysis of arbitrary
input words, derivation of markers, reduplication, external sandhi or accent
is attempted. Unaffected stems are unchanged only with respect to this slice.
-/

namespace Panini.Batch.B178

/-! ## Before y and cvi

The general lengthening stage precedes the shortening in 7.4.24. The
test for rī in 7.4.27 drops the marker condition of 7.4.25. See the
[Kāśikā on 7.4.24](https://ashtadhyayi.com/sutraani/7/4/24) and
[7.4.27](https://ashtadhyayi.com/sutraani/7/4/27).
-/

/-- Phonological onset and morphological features are independent inputs. -/
structure Features where
  startsY : Bool
  krt : Bool
  sarvadhatuka : Bool
  kitOrNgit : Bool
  deriving DecidableEq, Repr

def Features.yDomain (f : Features) : Bool :=
  f.startsY && !f.krt && !f.sarvadhatuka

inductive Context where
  | cvi | kyac | yak | yang | sha | benedictiveY
  | other (f : Features)
  deriving DecidableEq, Repr

/-- Only the named y-initial contexts and the residual feature inputs
are queried for the y rules. Śa and cvi are handled by name. -/
def Context.yDomain : Context → Bool
  | .kyac | .yak | .yang | .benedictiveY => true
  | .other f => f.yDomain
  | _ => false

def Context.marked : Context → Bool
  | .kyac | .yak | .yang | .benedictiveY => true
  | .other f => f.kitOrNgit
  | _ => false

inductive Final where
  | a | aa | i | u
  deriving DecidableEq, Repr

def Final.text : Final → String
  | .a => "a"
  | .aa => "ā"
  | .i => "i"
  | .u => "u"

def Final.long : Final → String
  | .a | .aa => "ā"
  | .i => "ī"
  | .u => "ū"

structure Base where
  body : String
  vowel : Final
  deriving DecidableEq, Repr

def Base.text (b : Base) : String := b.body ++ b.vowel.text

def lengthStage (v : Final) (s : Context) : String :=
  if s = .cvi ∨ (s.yDomain && s.marked) = true then v.long else v.text

inductive Preverb where
  | bare | ud | sam
  deriving DecidableEq, Repr

/-- The uncombined i of √i 'go'. The two prefixes have consonantal finals,
so this does not cover the ā + ī coalescence mentioned by the Kāśikā. -/
def eti (p : Preverb) (s : Context) : String :=
  let v := lengthStage .i s
  let left := match p with
    | .bare => ""
    | .ud => "ud"
    | .sam => "sam"
  left ++ (if p ≠ .bare ∧ s = .benedictiveY ∧ v = "ī" then "i" else v)

-- coverage: 7.4.24 | prefixedEti | Shortening of lengthened i in the y-initial benedictive with ud and sam versus the bare root.
theorem prefixedEti :
    lengthStage .i .benedictiveY = "ī" ∧
    eti .ud .benedictiveY ++ "yāt" = "udiyāt" ∧
    eti .sam .benedictiveY ++ "yāt" = "samiyāt" ∧
    eti .bare .benedictiveY ++ "yāt" = "īyāt" ∧
    eti .sam .yak = "samī" := by decide

-- coverage: 7.4.25 | lengthGuard | Exact four-feature guard for changing short a, i or u at the regular lengthening stage.
theorem lengthGuard (v : Final) (short : v ≠ .aa) (f : Features) :
    lengthStage v (.other f) ≠ v.text ↔
      f.startsY = true ∧ f.krt = false ∧ f.sarvadhatuka = false ∧ f.kitOrNgit = true := by
  cases v <;> simp [lengthStage, Context.yDomain, Context.marked, Features.yDomain,
    Final.long, Final.text, and_assoc] at *

/-- Overrides for ghrā/dhmā and for final a/ā. With kyac this is the
ordinary reading, before any lexical or Vedic specialization. -/
def ordinary (b : Base) (s : Context) : String :=
  let aClass := b.vowel = .a ∨ b.vowel = .aa
  let change := (aClass ∧ (s = .kyac ∨ s = .cvi)) ∨
    (s = .yang ∧ b.vowel = .aa ∧ (b.body = "ghr" ∨ b.body = "dhm"))
  b.body ++ (if change then "ī" else lengthStage b.vowel s)

-- coverage: 7.4.26 | cviLength | Cvi lengthens short i and u even outside the y-initial class.
theorem cviLength (b : String) :
    ordinary ⟨b, .i⟩ .cvi = b ++ "ī" ∧
    ordinary ⟨b, .u⟩ .cvi = b ++ "ū" := by
  simp [ordinary, lengthStage, Final.long]

example : ordinary ⟨"c", .i⟩ .yak ++ "yate" = "cīyate" ∧
    ordinary ⟨"st", .u⟩ .benedictiveY ++ "yāt" = "stūyāt" ∧
    ordinary ⟨"śuc", .i⟩ .cvi ++ "karoti" = "śucīkaroti" ∧
    ordinary ⟨"paṭ", .u⟩ .cvi ++ "bhavati" = "paṭūbhavati" := by decide

/-! ## Final short ṛ

For yak, y-initial benedictive liṅ and yaṅ we restrict roots to a
consonantal onset followed by ṛ. Each consonant occupies one token,
including an aspirated stop. The empty onset denotes arti. Neither
preverbs nor an external suṭ enter the onset count. Śa is tested on
single-consonant roots. The remaining contexts allow nominal stems too,
as their result is independent of the onset. No long ṝ inputs.
-/

def rFinal (onset : List String) (s : Context) : String :=
  match s with
  | .sha => "ri"
  | .yak | .benedictiveY => if onset.length = 1 then "ri" else "ar"
  | .yang => if onset.length = 1 then "rī" else "ar"
  | .cvi => "rī"
  | _ => if s.yDomain then "rī" else "ṛ"

def rStem (parts : List String) (s : Context) : String :=
  String.join parts ++ rFinal parts s

-- coverage: 7.4.27 | rLongDomain | Cvi and residual non-kṛt non-sārvadhātuka y-initial contexts take rī regardless of k or ṅ.
theorem rLongDomain (xs : List String) (f : Features) :
    rFinal xs .cvi = "rī" ∧ rFinal xs .kyac = "rī" ∧
    (rFinal xs (.other f) = "rī" ↔
      f.startsY = true ∧ f.krt = false ∧ f.sarvadhatuka = false) := by
  simp [rFinal, Context.yDomain, Features.yDomain, and_assoc]

/-- Contrast the two marker conditions on exactly the same residual suffix. -/
theorem unmarkedContrast (xs : List String) :
    let s := Context.other ⟨true, false, false, false⟩
    lengthStage .i s = "i" ∧ lengthStage .u s = "u" ∧ rFinal xs s = "rī" := by
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 7.4.28 | rShortContexts | A single onset consonant gives ri before śa, yak and y-initial benedictive liṅ, with two exclusions.
theorem rShortContexts (c : String) :
    rFinal [c] .sha = "ri" ∧ rFinal [c] .yak = "ri" ∧
    rFinal [c] .benedictiveY = "ri" ∧
    rFinal [c] (.other ⟨true, false, true, true⟩) = "ṛ" ∧
    rFinal [c] (.other ⟨false, false, false, true⟩) = "ṛ" := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

-- coverage: 7.4.29 | gunaDomain | In the consonantal onset model only arti or a cluster yields ar before yak and y-initial benedictive liṅ.
theorem gunaDomain (cs : List String) :
    (rFinal cs .yak = "ar" ∧ rFinal cs .benedictiveY = "ar") ↔
    cs = [] ∨ 2 ≤ cs.length := by
  cases cs with
  | nil => decide
  | cons c tail => cases tail <;> simp [rFinal]

-- coverage: 7.4.30 | intensiveGuna | Yaṅ shares the guṇa domain of yak but preserves rī for singleton onsets.
theorem intensiveGuna (cs : List String) :
    (rFinal cs .yang = "ar" ↔ rFinal cs .yak = "ar") ∧
    (rFinal cs .yang = "rī" ↔ cs.length = 1) := by
  by_cases h : cs.length = 1 <;> simp [rFinal, h]

example : rStem ["māt"] .cvi ++ "bhūtaḥ" = "mātrībhūtaḥ" ∧
    rStem ["pit"] .kyac ++ "yati" = "pitrīyati" ∧
    rStem ["k"] .yak ++ "yate" = "kriyate" ∧
    "saṃs" ++ rStem ["k"] .yak ++ "yate" = "saṃskriyate" ∧
    rStem [] .benedictiveY ++ "yāt" = "aryāt" ∧
    rStem ["s", "m"] .yak ++ "yate" = "smaryate" ∧
    "sā" ++ rStem ["s", "m"] .yang ++ "yate" = "sāsmaryate" := by decide

-- coverage: 7.4.31 | intensiveLongI | Ghrā and dhmā take ī before yaṅ with lexical and suffix controls.
theorem intensiveLongI :
    "je" ++ ordinary ⟨"ghr", .aa⟩ .yang ++ "yate" = "jeghrīyate" ∧
    "de" ++ ordinary ⟨"dhm", .aa⟩ .yang ++ "yate" = "dedhmīyate" ∧
    ordinary ⟨"ghr", .aa⟩ .yak = "ghrā" ∧
    ordinary ⟨"sth", .aa⟩ .yang = "sthā" := by decide

-- coverage: 7.4.32 | cviA | Cvi changes a and ā to ī in place of ordinary lengthening.
theorem cviA (b : String) :
    ordinary ⟨b, .a⟩ .cvi = b ++ "ī" ∧ ordinary ⟨b, .aa⟩ .cvi = b ++ "ī" := by
  simp [ordinary]

-- coverage: 7.4.33 | ordinaryKyacA | Before lexical and Vedic exceptions kyac changes a and ā to ī.
theorem ordinaryKyacA (b : String) :
    ordinary ⟨b, .a⟩ .kyac = b ++ "ī" ∧ ordinary ⟨b, .aa⟩ .kyac = b ++ "ī" := by
  simp [ordinary]

/-! ## Lexical and Vedic restrictions on kyac

Following the Kāśikā on 7.4.34–39, the semantic contrasts are tested
in ordinary speech. The Vedic branch distinguishes an ṛc from a yajus,
with a separate recension flag for the latter. We omit extensions in
vārttikas such as the expansion of the putra exception. The four
nipātanas of 7.4.36 are represented at the pre-kyac boundary only, in
the constructions illustrated there. No other derivatives are licensed.
-/

inductive Sense where
  | hunger | thirst | greed | ordinaryWish
  deriving DecidableEq, Repr

inductive Passage where
  | rc | yajus (kathaka : Bool) | otherVedic
  deriving DecidableEq, Repr

inductive Usage where
  | speech (sense : Sense)
  | vedic (passage : Passage)
  deriving DecidableEq, Repr

def speechBase (b : Base) (meaning : Sense) : String :=
  match b.text, meaning with
  | "aśana", .hunger | "dhana", .greed => b.body ++ "ā"
  | "udaka", .thirst => "udan"
  | _, _ => ordinary b .kyac

def vedicDefault (b : Base) : String :=
  if b.text ≠ "putra" ∧ (b.vowel = .a ∨ b.vowel = .aa) then b.text
  else ordinary b .kyac

def vedicBase (b : Base) (p : Passage) : String :=
  match b.text with
  | "duṣṭa" => "duras"
  | "draviṇa" => b.text ++ "s"
  | "vṛṣa" => b.text ++ "ṇ"
  | "riṣṭa" => "riṣaṇ"
  | "aśva" | "agha" => b.body ++ "ā"
  | "deva" | "sumna" =>
      if p = .yajus true then b.body ++ "ā" else vedicDefault b
  | "kavi" | "adhvara" | "pṛtanā" =>
      if p = .rc then b.body else vedicDefault b
  | _ => vedicDefault b

def kyacBase (b : Base) : Usage → String
  | .speech m => speechBase b m
  | .vedic p => vedicBase b p

-- coverage: 7.4.34 | semanticContrasts | Each special stem is selected exactly in its own meaning among the four modeled readings.
theorem semanticContrasts (m : Sense) :
    (kyacBase ⟨"aśan", .a⟩ (.speech m) = "aśanā" ↔ m = .hunger) ∧
    (kyacBase ⟨"udak", .a⟩ (.speech m) = "udan" ↔ m = .thirst) ∧
    (kyacBase ⟨"dhan", .a⟩ (.speech m) = "dhanā" ↔ m = .greed) := by
  cases m <;> decide

example :
    kyacBase ⟨"aśan", .a⟩ (.speech .hunger) ++ "yati" = "aśanāyati" ∧
    kyacBase ⟨"udak", .a⟩ (.speech .thirst) ++ "yati" = "udanyati" ∧
    kyacBase ⟨"dhan", .a⟩ (.speech .greed) ++ "yati" = "dhanāyati" ∧
    kyacBase ⟨"aśan", .a⟩ (.speech .ordinaryWish) ++ "yati" = "aśanīyati" ∧
    kyacBase ⟨"udak", .a⟩ (.speech .ordinaryWish) ++ "yati" = "udakīyati" ∧
    kyacBase ⟨"dhan", .a⟩ (.speech .ordinaryWish) ++ "yati" = "dhanīyati" := by decide

-- coverage: 7.4.35 | vedicBlock | Default Vedic a and ā retain their quantity except in putra before specialized rules.
theorem vedicBlock (p : Passage) (b : Base) (h : b.vowel = .a ∨ b.vowel = .aa)
    (ne : b.text ≠ "putra") :
    vedicDefault b = b.text ∧
    kyacBase ⟨"putr", .a⟩ (.vedic p) = "putrī" := by
  exact ⟨if_pos ⟨ne, h⟩, rfl⟩

example : kyacBase ⟨"mitr", .a⟩ (.vedic .otherVedic) ++ "yuḥ" = "mitrayuḥ" ∧
    kyacBase ⟨"mitr", .a⟩ (.speech .ordinaryWish) = "mitrī" := by decide

-- coverage: 7.4.36 | vedicLexical | Four exceptional pre-kyac shapes in their cited Vedic forms with a non-Vedic control.
theorem vedicLexical :
    kyacBase ⟨"duṣṭ", .a⟩ (.vedic .otherVedic) ++ "yuḥ" = "durasyuḥ" ∧
    kyacBase ⟨"draviṇ", .a⟩ (.vedic .rc) ++ "yuḥ" = "draviṇasyuḥ" ∧
    kyacBase ⟨"vṛṣ", .a⟩ (.vedic .rc) ++ "yati" = "vṛṣaṇyati" ∧
    kyacBase ⟨"riṣṭ", .a⟩ (.vedic .rc) ++ "yati" = "riṣaṇyati" ∧
    kyacBase ⟨"riṣṭ", .a⟩ (.speech .ordinaryWish) ++ "yati" = "riṣṭīyati" := by decide

-- coverage: 7.4.37 | vedicLongA | Aśva and agha override the Vedic default in every modeled Vedic context.
theorem vedicLongA (p : Passage) :
    kyacBase ⟨"aśv", .a⟩ (.vedic p) = "aśvā" ∧
    kyacBase ⟨"agh", .a⟩ (.vedic p) = "aghā" ∧
    kyacBase ⟨"aśv", .a⟩ (.speech .ordinaryWish) = "aśvī" := by
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 7.4.38 | kathakaOnly | Long ā for deva and sumna requires both a yajus and the Kāṭhaka recension.
theorem kathakaOnly (p : Passage) :
    (kyacBase ⟨"dev", .a⟩ (.vedic p) = "devā" ↔ p = .yajus true) ∧
    (kyacBase ⟨"sumn", .a⟩ (.vedic p) = "sumnā" ↔ p = .yajus true) := by
  cases p with
  | yajus k => cases k <;> decide
  | _ => decide

-- coverage: 7.4.39 | deletionOnlyInRc | In the modeled Vedic passages only ṛc deletes final i, a and ā of kavi, adhvara and pṛtanā respectively.
theorem deletionOnlyInRc (p : Passage) :
    (kyacBase ⟨"kav", .i⟩ (.vedic p) = "kav" ↔ p = .rc) ∧
    (kyacBase ⟨"adhvar", .a⟩ (.vedic p) = "adhvar" ↔ p = .rc) ∧
    (kyacBase ⟨"pṛtan", .aa⟩ (.vedic p) = "pṛtan" ↔ p = .rc) := by
  cases p with
  | yajus k => cases k <;> decide
  | _ => decide

/-! ## Substitutions at t-initial kit suffixes

Here the starting forms have ā already, including the forms of do and so
named by their presents. We distinguish the two roots with hā, retain both
outcomes of the optional rule and take only the ordinary, non-vow use of
śā. See [Kāśikā and Nyāsa on 7.4.40](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.40.htm)
and [7.4.41](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.41.htm).
This fragment is classical. It excludes the Vedic option of 7.4.44.
-/

inductive Root where
  | dyati | syati | ma | stha | sha | cha | dadhati | jahati | jihite
  deriving DecidableEq, Repr

def Root.onset : Root → String
  | .dyati => "d"
  | .syati => "s"
  | .ma => "m"
  | .stha => "sth"
  | .sha => "ś"
  | .cha => "ch"
  | .dadhati => "dh"
  | .jahati | .jihite => "h"

inductive Affix where
  | kta | ktavatu | ktva | ka | trc
  deriving DecidableEq, Repr

def Affix.surface : Affix → String
  | .kta => "ta"
  | .ktavatu => "tavat"
  | .ktva => "tvā"
  | .ka => "a"
  | .trc => "tṛ"

def Affix.tKit (s : Affix) : Bool :=
  s.surface.toList.head? == some 't' && s != .trc

/-- Ka has the marker but lacks initial t. Tṛc has t but lacks the marker. -/
theorem tKitInventory (s : Affix) :
    s.tKit = true ↔ s = .kta ∨ s = .ktavatu ∨ s = .ktva := by
  cases s <;> decide

def alternatives (r : Root) (s : Affix) : List String :=
  let original := r.onset ++ "ā"
  let withI := r.onset ++ "i"
  if s.tKit then
    match r with
    | .dyati | .syati | .ma | .stha => [withI]
    | .sha | .cha => [withI, original]
    | .dadhati => ["hi"]
    | .jahati => if s = .ktva then ["hi"] else [original]
    | .jihite => [original]
  else [original]

def attach (r : Root) (s : Affix) : List String :=
  (alternatives r s).map (· ++ s.surface)

-- coverage: 7.4.40 | mandatoryI | All four roots take i for the three modeled t-initial kit suffixes and fail each independent negative control.
theorem mandatoryI (s : Affix) :
    (alternatives .dyati s = ["di"] ↔ s.tKit = true) ∧
    (alternatives .syati s = ["si"] ↔ s.tKit = true) ∧
    (alternatives .ma s = ["mi"] ↔ s.tKit = true) ∧
    (alternatives .stha s = ["sthi"] ↔ s.tKit = true) := by
  cases s <;> decide

-- coverage: 7.4.41 | optionalI | In non-vow uses exactly śā and chā yield two alternatives and only before t-initial kit.
theorem optionalI (r : Root) (s : Affix) :
    (alternatives r s).length = 2 ↔
    (r = .sha ∨ r = .cha) ∧ s.tKit = true := by
  cases r <;> cases s <;> decide

example : attach .sha .kta = ["śita", "śāta"] ∧
    attach .cha .ktavatu = ["chitavat", "chātavat"] ∧
    attach .stha .kta = ["sthita"] := by decide

-- coverage: 7.4.42 | wholeDha | The whole dadhāti root becomes hi before the t-initial kit suffixes in this inventory.
theorem wholeDha (s : Affix) :
    alternatives .dadhati s = ["hi"] ↔ s.tKit = true := by
  cases s <;> decide

-- coverage: 7.4.43 | haDistinction | Only ktvā gives hi for jahāti, while homophonous jihīte remains hā throughout this local operation.
theorem haDistinction (s : Affix) :
    (alternatives .jahati s = ["hi"] ↔ s = .ktva) ∧
    alternatives .jihite s = ["hā"] := by
  cases s <;> decide

/-- In this finite system the shared output has exactly two sources. -/
theorem hiSources (r : Root) (s : Affix) :
    "hi" ∈ alternatives r s ↔
    (r = .dadhati ∧ s.tKit = true) ∨ (r = .jahati ∧ s = .ktva) := by
  cases r <;> cases s <;> decide

example : attach .dadhati .kta = ["hita"] ∧
    attach .dadhati .ktva = attach .jahati .ktva ∧
    attach .jahati .ktva = ["hitvā"] ∧ attach .jihite .ktva = ["hātvā"] := by decide

end Panini.Batch.B178
