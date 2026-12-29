import Std

/-!
# Present agent nouns in Aṣṭādhyāyī 3.2.152–171

The window inherits 3.2.123 and 3.2.134. The input is an analysed base in
normalized IAST and a reading. Output strings are unaccented nominal stems
before case endings. Each suffix is queried independently. Two positive
queries record two local derivations, without deciding general competition
between kṛts. A failed query can simply lie outside the fragment.

Sūtras and inherited terms, rows 921–940 of the pinned table
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt

Readings, examples and distinctions between homonyms follow the numbered
sections of Jinendrabuddhi's Nyāsa and Puṣpā Dīkṣita's Aṣṭādhyāyī Sahajabodha
https://sa.wikisource.org/wiki/काशिकाविवरणपञ्जिका/तृतीयोऽध्यायः/द्वितीयः_पादः
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/dhAtu-prakriyA/articles/dIxita-puShpA/3_kRdanta-prakaraNa/136_tRtIyAdhyAye_dvitIya_pAda/

Limits include single modifiers, selected lexical senses, and a small
inventory of morphophonemic alternations. The code does not infer the
reading from a sentence or derive the input dhātu from its upadeśa.
Vārttika extensions and alternative analyses of exceptional words are
outside the model.
-/

namespace Panini.Batch.B047

inductive Reading where
  | habit | characteristic | skill | episode
  deriving Repr, DecidableEq

inductive Role where
  | agent | objectAsAgent | patient
  deriving Repr, DecidableEq

structure Context where
  present : Bool := true
  reading : Reading := .habit
  role : Role := .agent
  vedic : Bool := false
  deriving Repr, DecidableEq

def usual : Context := {}
def chandas : Context := { vedic := true }
def spontaneous : Context := { role := .objectAsAgent }

def inScope (c : Context) : Bool :=
  c.present && c.reading != .episode && c.role != .patient

/-!
## Screening inherited yuc

The positive input conditions below use only 3.2.148 and the semantic
classes of 3.2.151. The exclusions also apply to candidates from other
sources, so the screening operation itself takes any list of candidates.
This is the regular prohibition. The discussions of madhusūdana under
3.2.153 include other routes to that form.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.152.htm
https://ashtadhyayi.com/sutraani/3/2/153
-/

inductive Krt where
  | yuc | ukan | sakan | ini | aluc | ru | kmarac | ghurac | kurac
  | kvarap | longUka | ra | u | ki | kin
  deriving Repr, DecidableEq

/-- Small code-point operations for reduction in the kernel. -/
def ends (r s : String) : Bool := s.toList.reverse.isPrefixOf r.toList.reverse
def clip (r : String) (n : Nat := 1) : String := String.mk (r.toList.reverse.drop n).reverse
def change (r : String) (c : Char) (v : String) : String :=
  String.mk (r.toList.flatMap fun x => if x == c then v.toList else [x])

def veto (r : String) : Bool :=
  ends r "y" || ["sūd", "dīp", "dīkṣ"].contains r

def screen (r : String) (ks : List Krt) : List Krt :=
  ks.filter fun k => k != .yuc || !veto r

theorem screening (r : String) (ks : List Krt) (k : Krt) :
    k ∈ screen r ks ↔ k ∈ ks ∧ (k ≠ .yuc ∨ veto r = false) := by
  simp [screen]

-- coverage: 3.2.152 | yFinalVeto | Any final y screens inherited yuc while preserving every competing affix
theorem yFinalVeto (r : String) (h : ends r "y" = true) (ks : List Krt) (k : Krt) :
    k ∈ screen r ks ↔ k ∈ ks ∧ k ≠ .yuc := by
  simp [screening, veto, h]

-- coverage: 3.2.153 | namedVeto | Regular inherited yuc exclusion for sūd, dīp and dīkṣ only affects yuc
theorem namedVeto (r : String) (h : r ∈ ["sūd", "dīp", "dīkṣ"]) (ks : List Krt) (k : Krt) :
    k ∈ screen r ks ↔ k ∈ ks ∧ k ≠ .yuc := by
  have hm : ["sūd", "dīp", "dīkṣ"].contains r = true := by simpa using h
  have hv : veto r = true := by rw [veto, hm, Bool.or_true]
  simp [screening, hv]

inductive Activity where
  | movement | sound | anger | adornment | other
  deriving Repr, DecidableEq

def yucPossible (c : Context) (r : String) (activity : Activity) (transitive : Bool) : Bool :=
  let candidate := match activity with
    | .movement | .sound => !transitive
    | .anger | .adornment => true
    | .other => false
  inScope c && c.role == .agent && candidate && (screen r [.yuc]).contains .yuc

theorem yucControls :
    yucPossible usual "cal" .movement false = true ∧
    yucPossible usual "cal" .movement true = false ∧
    yucPossible usual "knūy" .sound false = false ∧
    screen "dīp" [.yuc, .ra] = [.ra] ∧
    screen "kam" [.yuc, .ra] = [.yuc, .ra] := by decide

/-!
## Bases, suffixes and the left side of the boundary

Plain lexical names distinguish the roots cited in these rules, e.g.
vṛ for vṛṅ, dhe for dheṭ and i for iṇ. For vid, iṣ, śaṃs and sū we also
require explicit senses. The modifier field can include privative a or a
preceding member such as śrad. For san and kya the text is the analysed
derived stem with its final a still present. For ṇic and yaṅ the text
identifies the source root.
-/

inductive Kya where
  | kyac | kyang | kyash
  deriving Repr, DecidableEq

inductive Stage where
  | primary | nic | yang | san | kya (kind : Kya)
  deriving Repr, DecidableEq

inductive Sense where
  | ordinary | know | acquire | desire | motion | praise | impel | giveBirth
  deriving Repr, DecidableEq

structure Base where
  text : String
  pre : String := ""
  stage : Stage := .primary
  sense : Sense := .ordinary
  deriving Repr, DecidableEq

def simple (r : String) : Base := { text := r }
def joined (p r : String) : Base := { text := r, pre := p }
def readAs (r : String) (s : Sense) : Base := { text := r, sense := s }
def secondary (s : Stage) (r : String) : Base := { text := r, stage := s }

def bareIn (b : Base) (rs : List String) : Bool :=
  b == simple b.text && rs.contains b.text

/-- Local residues after the loss of the indicatory sounds. The yuc
    branch is used only for screening, with no stem production below. -/
def residue : Krt → String
  | .yuc => "ana"
  | .ukan => "uka"
  | .sakan => "āka"
  | .ini => "in"
  | .aluc => "ālu"
  | .ru => "ru"
  | .kmarac => "mara"
  | .ghurac | .kurac => "ura"
  | .kvarap => "vara"
  | .longUka => "ūka"
  | .ra => "ra"
  | .u => "u"
  | .ki | .kin => "i"

/-- Restricted final guṇa, with glide realization before a vowel. -/
def grade (r : String) (beforeVowel : Bool) : String :=
  match r.toList.reverse with
  | 'i' :: cs => String.mk cs.reverse ++ (if beforeVowel then "ay" else "e")
  | 'u' :: cs | 'ū' :: cs => String.mk cs.reverse ++ (if beforeVowel then "av" else "o")
  | 'ṛ' :: cs => String.mk cs.reverse ++ "ar"
  | _ => r

/-- The selected ukañ examples include strong grade, the ā-final
    extension, and the special consonant alternations of han. Prefixed
    inputs are restricted to the pairings illustrated in the Kāśikā.
    https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.2.154.htm -/
def ukaBase (b : Base) : Option String := do
  guard (b.stage == .primary && b.sense == .ordinary)
  guard (b.pre == "" || (b.pre == "upa" && ["laṣ", "pad", "sthā"].contains b.text) ||
    (b.pre == "pra" && ["pat", "bhū", "vṛṣ"].contains b.text) ||
    (b.pre == "ā" && ["han", "gam"].contains b.text))
  let stem ← match b.text with
    | "laṣ" | "pat" | "pad" | "kam" | "gam" => some (change b.text 'a' "ā")
    | "sthā" => some (b.text ++ "y")
    | "bhū" => some "bhāv"
    | "vṛṣ" => some "varṣ"
    | "han" => some "ghāt"
    | "śṝ" => some "śār"
    | _ => none
  return b.pre ++ stem

/-- The inherited ini group includes examples with specific modifiers.
    The two vowel-initial bases selected here have preceding i → y. -/
def iniBase (b : Base) : Option String := do
  guard (if b.text == "ju" then b == joined "pra" "ju" else
    bareIn b ["ji", "dṛ", "kṣi", "i", "vam"] ||
    b == joined "vi" "śri" || b == joined "ati" "i" || b == joined "a" "vyath" ||
    b == joined "abhi" "am" || b == joined "pari" "bhū" ||
    b == { text := "sū", pre := "pra", sense := .impel })
  let p := if ends b.pre "i" && ["i", "am"].contains b.text then clip b.pre ++ "y"
           else b.pre
  return p ++ grade b.text true

/-- Curādi source roots select the -ay- realization. The other three
    compounds have a shared ā boundary and one lexical consonant change. -/
def aluBase (b : Base) : Option String :=
  if b == secondary .nic b.text && ["spṛh", "gṛh", "pat"].contains b.text then
    some (b.text ++ "ay")
  else if b == simple "day" then some b.text
  else if b == joined "ni" "drā" || b == joined "tad" "drā" || b == joined "śrad" "dhā" then
    some ((if b.pre == "tad" then "tan" else b.pre) ++ clip b.text)
  else none

/-- For pit kvarap a final short vowel in this inventory takes tuk.
    The 3.2.164 exception first removes the final nasal of gam. -/
def kvarapBase (b : Base) : Option String := do
  guard (bareIn b ["i", "naś", "ji", "sṛ", "gam"])
  let r := if b.text == "gam" then clip b.text else b.text
  return if ['i', 'ṛ', 'a'].contains (r.toList.getLast?.getD ' ') then r ++ "t" else r

/-- Selected yaṅ bases after loss of the ya material. The nasal of
    daṃś has already disappeared in the daś of the sūtra.
    https://avg-sanskrit.org/sutras/3-2-165.html
    https://akshara.ru/kaumudi/66?scroll=kaumudi-32157 -/
def longUkaBase (b : Base) : Option String :=
  if b == simple "jāgṛ" then some (grade b.text true)
  else if b == secondary .yang b.text then
    match b.text with
    | "yaj" => some ("yā" ++ b.text)
    | "jap" => some ("jañ" ++ b.text)
    | "daṃś" => some ("dan" ++ change b.text 'ṃ' "")
    | _ => none
  else none

/-- U inherited from 3.2.168. Lexicalized num in vid and the palatal
    outcome in iṣ are confined to the explicitly indicated senses.
    https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.2.168.htm
    https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.170.htm -/
def uBase (vedic : Bool) (b : Base) : Option String :=
  match b.stage with
  | .primary =>
    if b == simple "bhikṣ" || b == { text := "śaṃs", pre := "ā", sense := .desire } then
      some (b.pre ++ b.text)
    else if b == readAs "vid" .know then some (clip b.text ++ "nd")
    else if b == readAs "iṣ" .desire then some (clip b.text ++ "cch")
    else none
  | .san =>
    if b.pre == "" && b.sense == .ordinary && ends b.text "a" then some (clip b.text) else none
  | .kya _ =>
    if b.pre == "" && b.sense == .ordinary && vedic && ends b.text "ya" then
      some (clip b.text)
    else none
  | _ => none

/-!
The structural Vedic test in 3.2.171 is broader than the set of liṭ-like
reduplicated forms implemented here. The two kṛts differ in markers, but
both leave i. The examples are unaccented, with special reduplication and
weak grades supplied only for the listed roots.
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.2.171.htm
https://ashtadhyayi.com/sutraani/3/2/171
For the long ṝ spellings and the Vedic ur outcome see Vasu under 7.1.103
https://sanskritvidya.com/hi/panini/7/1/103
-/

def perfectEligible (vedic : Bool) (b : Base) : Bool :=
  vedic && b == simple b.text &&
    (ends b.text "ā" || ends b.text "ṛ" || ends b.text "ṝ" ||
     ["gam", "han", "jan"].contains b.text)

def perfectBase (vedic : Bool) (b : Base) : Option String := do
  guard (perfectEligible vedic b)
  match b.text with
  | "pā" | "dā" => return change b.text 'ā' "a" ++ clip b.text
  | "gam" => return "ja" ++ change b.text 'a' ""
  | "han" => return "ja" ++ "ghn"
  | "jan" => return "ja" ++ "jñ"
  | "tṝ" => return "ta" ++ "tur"
  | "gṝ" => return "ja" ++ "gur"
  | _ => none

/-!
## Joint dispatch

The karmakartṛ use of bhañj, bhid and chid is represented separately.
Only that use is included for those roots. With ghurac the mid vowel is
strengthened and bhañj shows the velar outcome. With kurac the i of
vid, bhid and chid is retained.
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.2.160.htm
https://avg-sanskrit.org/sutras/3-2-161.html
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.167.htm
-/

def spontaneousBase (b : Base) (k : Krt) : Option String :=
    match k with
    | .ghurac => if b == simple "bhañj" then some (clip b.text 2 ++ "ṅg") else none
    | .kurac => if bareIn b ["bhid", "chid"] then some b.text else none
    | _ => none

def agentBase (vedic : Bool) (b : Base) (k : Krt) : Option String :=
    match k with
    | .yuc => none
    | .ukan => ukaBase b
    | .sakan =>
      if bareIn b ["jalp", "bhikṣ", "kuṭṭ", "luṇṭ", "vṛ"] then some (grade b.text true)
      else none
    | .ini => iniBase b
    | .aluc => aluBase b
    | .ru =>
      if bareIn b ["dā", "dhe", "si", "śad", "sad"] then
        some (if b.text == "dhe" then "dhā" else grade b.text false)
      else none
    | .kmarac => if bareIn b ["sṛ", "ghas", "ad"] then some b.text else none
    | .ghurac => if bareIn b ["bhās", "mid"] then some (change b.text 'i' "e") else none
    | .kurac => if b == readAs "vid" .know then some b.text else none
    | .kvarap => kvarapBase b
    | .longUka => longUkaBase b
    | .ra =>
      if bareIn b ["nam", "kamp", "smi", "kam", "hiṃs", "dīp"] || b == joined "a" "jas" then
        some (b.pre ++ grade b.text false)
      else none
    | .u => uBase vedic b
    | .ki | .kin => perfectBase vedic b

def leftSide (c : Context) (b : Base) (k : Krt) : Option String :=
  if c.role == .objectAsAgent then spontaneousBase b k else agentBase c.vedic b k

/-- Positive derivations for 3.2.154–171. See 'screen' for 3.2.152–153. -/
def derive (c : Context) (b : Base) (k : Krt) : Option String :=
  if inScope c then (leftSide c b k).map (· ++ residue k) else none

theorem derivationScope (c : Context) (b : Base) (k : Krt) (w : String)
    (h : derive c b k = some w) :
    c.present = true ∧ c.reading ≠ .episode ∧ c.role ≠ .patient := by
  have hc : inScope c = true := by
    by_cases hs : inScope c = true
    · exact hs
    · simp [derive, hs] at h
  simpa [inScope, and_assoc] using hc

theorem suffixRetained (c : Context) (b : Base) (k : Krt) (w : String)
    (h : derive c b k = some w) :
    ∃ a, leftSide c b k = some a ∧ w = a ++ residue k := by
  unfold derive at h
  split at h
  · cases ha : leftSide c b k with
    | none => simp [ha] at h
    | some a => exact ⟨a, rfl, by simpa [ha] using h.symm⟩
  · contradiction

theorem episodeExcluded (c : Context) (b : Base) (k : Krt) :
    derive { c with reading := .episode } b k = none := by
  simp [derive, inScope]

/-! ## Checked contrasts in the shared context -/

-- coverage: 3.2.154 | ukaGrades | Ukañ on selected simple and prefixed roots with vowel grade and the sthā extension
theorem ukaGrades :
    derive usual (joined "upa" "laṣ") .ukan = some "upalāṣuka" ∧
    derive usual (joined "pra" "pat") .ukan = some "prapātuka" ∧
    derive usual (joined "upa" "pad") .ukan = some "upapāduka" ∧
    derive usual (joined "upa" "sthā") .ukan = some "upasthāyuka" ∧
    derive usual (joined "pra" "bhū") .ukan = some "prabhāvuka" ∧
    derive usual (joined "pra" "vṛṣ") .ukan = some "pravarṣuka" ∧
    derive usual (joined "ā" "han") .ukan = some "āghātuka" ∧
    derive usual (simple "kam") .ukan = some "kāmuka" ∧
    derive usual (simple "śṝ") .ukan = some "śāruka" ∧
    derive usual (simple "jalp") .ukan = none := by decide

-- coverage: 3.2.155 | sakanContrast | Ṣākan gives āka on the five named roots including the graded vṛṅ base
theorem sakanContrast :
    (["jalp", "bhikṣ", "kuṭṭ", "luṇṭ", "vṛ"].map fun r => derive usual (simple r) .sakan) =
      [some "jalpāka", some "bhikṣāka", some "kuṭṭāka", some "luṇṭāka", some "varāka"] ∧
    derive usual (simple "jap") .sakan = none := by decide

-- coverage: 3.2.156 | juIni | The pra modifier is necessary and sufficient for ini on the simple ju base
theorem juIni (p : String) :
    derive usual (joined p "ju") .ini = if p = "pra" then some "prajavin" else none := by
  by_cases hp : p = "pra"
  · subst p
    decide
  · rw [if_neg hp]
    have h : (joined p "ju" == joined "pra" "ju") = false := by simp [joined, hp]
    change (iniBase (joined p "ju")).map (· ++ "in") = none
    have ht : (joined p "ju").text = "ju" := rfl
    simp [iniBase, ht, h, guard]

-- coverage: 3.2.157 | iniExtension | Inherited ini after ji and selected modified bases with sense restriction on pra-sū
theorem iniExtension :
    derive usual (simple "ji") .ini = some "jayin" ∧
    derive usual (simple "dṛ") .ini = some "darin" ∧
    derive usual (simple "kṣi") .ini = some "kṣayin" ∧
    derive usual (joined "vi" "śri") .ini = some "viśrayin" ∧
    derive usual (joined "ati" "i") .ini = some "atyayin" ∧
    derive usual (simple "vam") .ini = some "vamin" ∧
    derive usual (joined "a" "vyath") .ini = some "avyathin" ∧
    derive usual (joined "abhi" "am") .ini = some "abhyamin" ∧
    derive usual (joined "pari" "bhū") .ini = some "paribhavin" ∧
    derive usual { text := "sū", pre := "pra", sense := .impel } .ini = some "prasavin" ∧
    derive usual { text := "sū", pre := "pra", sense := .giveBirth } .ini = none := by decide

-- coverage: 3.2.158 | aluContrasts | Āluc distinguishes ṇic bases, day, and the three listed compounds
theorem aluContrasts :
    derive usual (secondary .nic "spṛh") .aluc = some "spṛhayālu" ∧
    derive usual (secondary .nic "gṛh") .aluc = some "gṛhayālu" ∧
    derive usual (secondary .nic "pat") .aluc = some "patayālu" ∧
    derive usual (simple "pat") .aluc = none ∧
    derive usual (simple "day") .aluc = some "dayālu" ∧
    derive usual (joined "ni" "drā") .aluc = some "nidrālu" ∧
    derive usual (joined "tad" "drā") .aluc = some "tandrālu" ∧
    derive usual (joined "śrad" "dhā") .aluc = some "śraddhālu" := by decide

-- coverage: 3.2.159 | ruContrasts | Unprefixed ru with the dheṭ and si grade alternations and distinct śad and sad
theorem ruContrasts :
    (["dā", "dhe", "si", "śad", "sad"].map fun r => derive usual (simple r) .ru) =
      [some "dāru", some "dhāru", some "seru", some "śadru", some "sadru"] ∧
    derive usual (simple "sṛ") .ru = none := by decide

-- coverage: 3.2.160 | maraPreservesGrade | Kmarac preserves the unstrengthened base of sṛ, ghas and ad
theorem maraPreservesGrade :
    (["sṛ", "ghas", "ad"].map fun r => derive usual (simple r) .kmarac) =
      [some "sṛmara", some "ghasmara", some "admara"] ∧
    derive usual (simple "si") .kmarac = none := by decide

-- coverage: 3.2.161 | ghuracRole | Karmakartṛ bhañj shows a velar outcome while bhās and mid allow the ordinary agent
theorem ghuracRole :
    derive spontaneous (simple "bhañj") .ghurac = some "bhaṅgura" ∧
    derive usual (simple "bhañj") .ghurac = none ∧
    derive usual (simple "bhās") .ghurac = some "bhāsura" ∧
    derive usual (simple "mid") .ghurac = some "medura" ∧
    derive usual (simple "mid") .kurac = none := by decide

-- coverage: 3.2.162 | kuracReadings | Kurac retains i with vid in the knowledge sense and karmakartṛ bhid and chid
theorem kuracReadings :
    derive usual (readAs "vid" .know) .kurac = some "vidura" ∧
    derive usual (readAs "vid" .acquire) .kurac = none ∧
    derive spontaneous (simple "bhid") .kurac = some "bhidura" ∧
    derive spontaneous (simple "chid") .kurac = some "chidura" ∧
    derive spontaneous (simple "bhid") .ghurac = none := by decide

-- coverage: 3.2.163 | kvarapTuk | Short vowels take t before vara in i, ji and sṛ while naś lacks it
theorem kvarapTuk :
    (["i", "naś", "ji", "sṛ"].map fun r => derive usual (simple r) .kvarap) =
      [some "itvara", some "naśvara", some "jitvara", some "sṛtvara"] ∧
    derive usual (simple "ju") .kvarap = none := by decide

-- coverage: 3.2.164 | gamException | Gam loses m before the short-vowel t operation in gatvara, with retention in ā-gāmuka
theorem gamException :
    kvarapBase (simple "gam") = some "gat" ∧
    derive usual (simple "gam") .kvarap = some "gatvara" ∧
    derive usual (joined "ā" "gam") .ukan = some "āgāmuka" ∧
    derive usual (simple "kam") .kvarap = none := by decide

-- coverage: 3.2.165 | jagrGrade | Guṇa in jāgṛ with long ūka contrasted with ukañ
theorem jagrGrade :
    derive usual (simple "jāgṛ") .longUka = some "jāgarūka" ∧
    derive usual (simple "jāgṛ") .ukan = none ∧
    derive usual (simple "kam") .longUka = none := by decide

-- coverage: 3.2.166 | intensiveUka | Three yaṅ inputs produce reduplicated ūka stems and their simple counterparts fail
theorem intensiveUka :
    (["yaj", "jap", "daṃś"].map fun r => derive usual (secondary .yang r) .longUka) =
      [some "yāyajūka", some "jañjapūka", some "dandaśūka"] ∧
    (["yaj", "jap", "daṃś"].map fun r => derive usual (simple r) .longUka) =
      [none, none, none] := by decide

-- coverage: 3.2.167 | raAndVeto | Agent ra with smi grade, privative jas and dīp despite the yuc veto
theorem raAndVeto :
    derive usual (simple "nam") .ra = some "namra" ∧
    derive usual (simple "kamp") .ra = some "kampra" ∧
    derive usual (simple "smi") .ra = some "smera" ∧
    derive usual (joined "a" "jas") .ra = some "ajasra" ∧
    derive usual (simple "jas") .ra = none ∧
    derive usual (simple "kam") .ra = some "kamra" ∧
    derive usual (simple "hiṃs") .ra = some "hiṃsra" ∧
    derive usual (simple "dīp") .ra = some "dīpra" ∧
    screen "dīp" [.yuc, .ra] = [.ra] := by decide

-- coverage: 3.2.168 | sanU | In either register an analysed a-final san stem loses final a before u
theorem sanU (v : Bool) (r : String) (hr : ends r "a" = true) :
    derive { vedic := v } (secondary .san r) .u = some (clip r ++ "u") := by
  change (uBase v (secondary .san r)).map (· ++ "u") = _
  simp [uBase, secondary, hr]

theorem sanAndSimple :
    derive usual (secondary .san "cikīrṣa") .u = some "cikīrṣu" ∧
    derive usual (simple "san") .u = none ∧
    derive usual (simple "bhikṣ") .u = some "bhikṣu" ∧
    derive usual { text := "śaṃs", pre := "ā", sense := .desire } .u = some "āśaṃsu" ∧
    derive usual { text := "śaṃs", pre := "ā", sense := .praise } .u = none := by decide

-- coverage: 3.2.169 | uExceptions | Nasal insertion in vid and the cch outcome in iṣ are restricted by sense
theorem uExceptions :
    derive usual (readAs "vid" .know) .u = some "vindu" ∧
    derive usual (readAs "vid" .acquire) .u = none ∧
    derive usual (readAs "iṣ" .desire) .u = some "icchu" ∧
    derive usual (readAs "iṣ" .motion) .u = none := by decide

-- coverage: 3.2.170 | kyaRegister | For all three kinds of analysed ya-final kya bases, u requires Vedic usage
theorem kyaRegister (v : Bool) (k : Kya) (r : String) (hr : ends r "ya" = true) :
    derive { vedic := v } (secondary (.kya k) r) .u = some (clip r ++ "u") ↔ v = true := by
  change (uBase v (secondary (.kya k) r)).map (· ++ "u") = _ ↔ _
  cases v <;> simp [uBase, secondary, hr]

theorem kyaExamples :
    derive chandas (secondary (.kya .kyac) "mitraya") .u = some "mitrayu" ∧
    derive chandas (secondary (.kya .kyang) "sumnaya") .u = some "sumnayu" ∧
    derive chandas (secondary (.kya .kyash) "saṃsvedaya") .u = some "saṃsvedayu" ∧
    derive usual (secondary (.kya .kyac) "mitraya") .u = none := by decide

theorem perfectPair (c : Context) (b : Base) :
    derive c b .ki = derive c b .kin := by rfl

theorem perfectRegister (c : Context) (b : Base) (hc : c.vedic = false) :
    derive c b .ki = none ∧ derive c b .kin = none := by
  have hp : perfectBase c.vedic b = none := by rw [hc]; rfl
  simp [derive, leftSide, spontaneousBase, agentBase, hp]

-- coverage: 3.2.171 | litContrast | Vedic ki and kin with selected liṭ-like weak reduplicated stems and a root outside the class
theorem litContrast :
    derive chandas (simple "pā") .ki = some "papi" ∧
    derive chandas (simple "dā") .kin = some "dadi" ∧
    derive chandas (simple "tṝ") .ki = some "taturi" ∧
    derive chandas (simple "gṝ") .kin = some "jaguri" ∧
    derive chandas (simple "gam") .ki = some "jagmi" ∧
    derive chandas (simple "han") .kin = some "jaghni" ∧
    derive chandas (simple "jan") .ki = some "jajñi" ∧
    perfectEligible true (simple "bhṛ") = true ∧
    perfectEligible true (simple "pat") = false ∧
    derive usual (simple "gam") .kin = none := by decide

end Panini.Batch.B047
