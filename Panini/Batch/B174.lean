import Std

/-!
# Local aṅga operations, Aṣṭādhyāyī 7.3.64–83

The source numbering follows the pinned sūtrapāṭha in the assignment.
The examples, contrasts and readings here follow the Kāśikāvṛtti on
7.3.64–83, https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
and the parallel text at https://www.ashtadhyayi.com/kashika/28 .

The interfaces take an already segmented root or aṅga in IAST, with its
lexical identity and the adjoining affix supplied by the derivation. No
claim is made about licensing affixes, computing the intended sense,
accent, or the operations preceding and following the displayed steps.
Sameness of output always means sameness at the indicated stage.
-/

namespace Panini.Batch.B174

/-- Guṇa, spelling out the liquid after a. Only single vowel nuclei
are used. Other letters pass through unchanged. -/
def guna : Char → String
  | 'i' | 'ī' => "e"
  | 'u' | 'ū' => "o"
  | 'ṛ' | 'ṝ' => "ar"
  | 'ḷ' => "al"
  | v => String.singleton v

/-! ## 7.3.64–69. Two endings, two independent reasons for velars

The ka computation is the special prescription for uc. For ṇyat we start
with the default c → k, j → g from 7.3.52 and compute its exceptions.
The vocalism used to display the resulting stems is limited to the simple
roots in these examples. The model treats the naming of the pra-vac text
as an instance of 7.3.66, following the first reading of the Kāśikā. It
does not handle the special day name avivākya or vārttika extensions.
-/

inductive Palatal where
  | c | j
  deriving DecidableEq, Repr

def Palatal.sound : Palatal → Char | .c => 'c' | .j => 'j'
def Palatal.velar : Palatal → Char | .c => 'k' | .j => 'g'

structure CJRoot where
  onset : String
  vowel : Char
  stop : Palatal
  deriving DecidableEq, Repr

def CJRoot.spelling (r : CJRoot) : String := (r.onset.push r.vowel).push r.stop.sound

/-- Only this one special ka prescription is queried. -/
def specialKa (r : CJRoot) : Option String :=
  if r.spelling = "uc" then
    some ((r.onset ++ guna r.vowel).push r.stop.velar ++ "a")
  else none

-- coverage: 7.3.64 | oka | Both guṇa and velarization at ka for uc, with a control root.
theorem oka :
    specialKa ⟨"", 'u', .c⟩ = some "oka" ∧
    specialKa ⟨"r", 'u', .c⟩ = none := by decide

inductive Sense where
  | ordinary | necessity | linguisticName | possible | food
  deriving DecidableEq, Repr

/-- The preverb is separate from the root. The necessity compound's
first member is external to this local derivation. -/
def retain (r : CJRoot) (pre : String) (s : Sense) : Bool :=
  let w := r.spelling
  s == .necessity ||
    ["yaj", "yāc", "ruc", "ṛc"].contains w ||
    (w == "vac" && (pre == "pra" || s != .linguisticName)) ||
    (w == "yuj" && (pre == "pra" || pre == "ni") && s == .possible) ||
    (w == "bhuj" && s == .food)

def nyatStop (r : CJRoot) (pre : String) (s : Sense) : Char :=
  if retain r pre s then r.stop.sound else r.stop.velar

def nyat (r : CJRoot) (pre : String) (s : Sense) : String :=
  let v := if r.vowel = 'a' then "ā" else guna r.vowel
  pre ++ ((r.onset ++ v).push (nyatStop r pre s)) ++ "ya"

/-- Across both stop series and all senses, the output at the stop
position diagnoses the exception unambiguously. -/
theorem retention_iff (r : CJRoot) (pre : String) (s : Sense) :
    nyatStop r pre s = r.stop.sound ↔ retain r pre s = true := by
  unfold nyatStop
  cases retain r pre s <;> cases r.stop <;> decide

-- coverage: 7.3.65 | necessity | Necessity blocks the default for either palatal at ṇyat.
theorem necessity (r : CJRoot) (pre : String) :
    nyatStop r pre .necessity = r.stop.sound := by
  rw [retention_iff]
  simp [retain]

theorem pac_contrast :
    nyat ⟨"p", 'a', .c⟩ "" .necessity = "pācya" ∧
    nyat ⟨"p", 'a', .c⟩ "" .ordinary = "pākya" := by decide

-- coverage: 7.3.66 | lexical_retention | The five named inputs including pra-vac as a linguistic name.
theorem lexical_retention :
    nyat ⟨"y", 'a', .j⟩ "" .ordinary = "yājya" ∧
    nyat ⟨"y", 'ā', .c⟩ "" .ordinary = "yācya" ∧
    nyat ⟨"r", 'u', .c⟩ "" .ordinary = "rocya" ∧
    nyat ⟨"v", 'a', .c⟩ "pra" .linguisticName = "pravācya" ∧
    nyat ⟨"", 'ṛ', .c⟩ "" .ordinary = "arcya" := by decide

-- coverage: 7.3.67 | vac_reading | Unprefixed vac retains c except in the linguistic-name sense.
theorem vac_reading (s : Sense) :
    nyat ⟨"v", 'a', .c⟩ "" s = if s = .linguisticName then "vākya" else "vācya" := by
  cases s <;> decide

-- coverage: 7.3.68 | yuj_readings | Possibility distinguishes prayojya and niyojya from ordinary velar forms.
theorem yuj_readings :
    let r : CJRoot := ⟨"y", 'u', .j⟩
    nyat r "pra" .possible = "prayojya" ∧ nyat r "pra" .ordinary = "prayogya" ∧
    nyat r "ni" .possible = "niyojya" ∧ nyat r "ni" .ordinary = "niyogya" ∧
    nyat r "" .possible = "yogya" := by decide

-- coverage: 7.3.69 | bhuj_readings | Food versus ordinary use of unprefixed bhuj at ṇyat.
theorem bhuj_readings :
    nyat ⟨"bh", 'u', .j⟩ "" .food = "bhojya" ∧
    nyat ⟨"bh", 'u', .j⟩ "" .ordinary = "bhogya" := by decide

/-! ## 7.3.70–73. Final loss, whole-affix loss and optionality

Return all available realizations at the particular position. The
following material is left untouched. In particular the optional loss
at leṭ precedes the realization of its augment. See also Vasu and the
Kāśikā at https://sanskritvidya.com/panini/7/3/70 .
-/

inductive Affix where
  | letVedic | shyan | shap | sha | shna | yak | jus | jusWithYasut | other
  deriving DecidableEq, Repr

/-- The caller identifies the vowel and any material on either side.
For root-specific tests the complete root is reconstructed first. -/
structure Stem where
  left : String
  vowel : Char
  right : String
  deriving DecidableEq, Repr

def Stem.text (x : Stem) : String := x.left.push x.vowel ++ x.right

def Stem.grade (x : Stem) : String := x.left ++ guna x.vowel ++ x.right

/-- `ghu` denotes the lexical designation, restricted here to the
dā and dhā class with final ā. -/
def stemLoss (x : Stem) (ghu : Bool) (a : Affix) : List String :=
  if x.right = "" ∧ x.vowel = 'ā' ∧ ghu = true ∧ a = .letVedic then
    [x.text, x.left]
  else if x.right = "" ∧ x.vowel = 'o' ∧ a = .shyan then
    [x.left]
  else [x.text]

-- coverage: 7.3.70 | ghu_optional | Two branches exactly for ā-final ghu at leṭ in the stem-loss operation.
theorem ghu_optional (x : Stem) (g : Bool) (a : Affix) :
    (stemLoss x g a).length = 2 ↔
      x.right = "" ∧ x.vowel = 'ā' ∧ g = true ∧ a = .letVedic := by
  unfold stemLoss
  split
  · simp_all
  · split <;> simp_all

-- coverage: 7.3.71 | o_shyan | Drop just final o before śyan and retain it before other modeled affixes.
theorem o_shyan (l : String) (a : Affix) :
    stemLoss ⟨l, 'o', ""⟩ false a =
      if a = .shyan then [l] else [l.push 'o'] := by
  simp [stemLoss, Stem.text]

theorem stem_loss_controls :
    stemLoss ⟨"dad", 'ā', ""⟩ true .letVedic = ["dadā", "dad"] ∧
    stemLoss ⟨"dadh", 'ā', ""⟩ true .letVedic = ["dadhā", "dadh"] ∧
    stemLoss ⟨"ś", 'o', ""⟩ false .shyan = ["ś"] ∧
    stemLoss ⟨"bh", 'o', "j"⟩ false .shyan = ["bhoj"] := by decide

inductive Pada where
  | parasmai | atmane
  deriving DecidableEq, Repr

/-- The visible following ending and its grammatical pada are supplied.
Testing the first IAST character suffices for vowel onset and for the
dental initials of the endings here (including th, dh and labiodental v).
Kāśikā 7.3.73 explicitly includes vahi. -/
structure Ending where
  pada : Pada
  text : String
  deriving DecidableEq, Repr

def Ending.vocalic (e : Ending) : Bool :=
  e.text.toList.head?.any (fun c => "aāiīuūṛṝḷeo".toList.contains c)

def Ending.dental (e : Ending) : Bool :=
  e.text.toList.head?.any (fun c => "tdnlsv".toList.contains c)

/-- This follows from the two character inventories. No exclusivity
of phonetic conditions needs to be supplied by the caller. -/
theorem dental_not_vowel (e : Ending) (h : e.dental = true) : e.vocalic = false := by
  unfold Ending.dental at h
  unfold Ending.vocalic
  cases he : e.text.toList.head? with
  | none => rfl
  | some c =>
    rw [he] at h
    change ['t', 'd', 'n', 'l', 's', 'v'].contains c = true at h
    simp at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Only the ksa slot is returned, before any retroflexion or further
phonological interaction with the root or the ending. -/
def ksa (root : String) (e : Ending) : List String :=
  if e.vocalic then ["ks"]
  else if root ∈ ["duh", "dih", "lih", "guh"] ∧ e.pada = .atmane ∧ e.dental then
    ["ksa", ""]
  else ["ksa"]

-- coverage: 7.3.72 | loses_only_a | The one-letter truncation of ksa occurs exactly before vowel-initial endings.
theorem loses_only_a (root : String) (e : Ending) :
    "ks" ∈ ksa root e ↔ e.vocalic = true := by
  unfold ksa
  split
  · simp_all
  · split <;> simp_all

-- coverage: 7.3.73 | ksa_optional | Whole ksa can disappear only as an option for four roots before dental middle endings.
theorem ksa_optional (root : String) (e : Ending) :
    "" ∈ ksa root e ↔
      root ∈ ["duh", "dih", "lih", "guh"] ∧
        e.pada = .atmane ∧ e.dental = true := by
  unfold ksa
  split
  · rename_i hv
    have hd : e.dental ≠ true := by
      intro h
      rw [dental_not_vowel e h] at hv
      contradiction
    simp [hd]
  · split <;> simp_all

theorem ksa_coexistence (root : String) (e : Ending) :
    "" ∈ ksa root e → "ksa" ∈ ksa root e := by
  unfold ksa
  split
  · simp
  · split <;> simp

theorem ksa_contrasts :
    ksa "duh" ⟨.atmane, "ātām"⟩ = ["ks"] ∧
    ksa "duh" ⟨.atmane, "ta"⟩ = ["ksa", ""] ∧
    ksa "dih" ⟨.atmane, "thās"⟩ = ["ksa", ""] ∧
    ksa "lih" ⟨.atmane, "dhvam"⟩ = ["ksa", ""] ∧
    ksa "guh" ⟨.atmane, "vahi"⟩ = ["ksa", ""] ∧
    ksa "duh" ⟨.atmane, "mahi"⟩ = ["ksa"] ∧
    ksa "duh" ⟨.parasmai, "t"⟩ = ["ksa"] ∧
    ksa "puṣ" ⟨.atmane, "ta"⟩ = ["ksa"] := by decide

/-! ## 7.3.74–83. Operations before a marked suffix and before jus

The marked suffixes in the model are śyan, śap, śa and śnā. Even when
śyan and yak both leave ya on the surface, only the former is śit.
Unchanged output denotes absence of these local changes, with no claim
about other rules. Rule 7.3.78 has a separate interface returning the
thematic stem *including* a, as explained below.

Root spellings refer only to the named lexical entries. The extra
fields distinguish the udit iṣ of 7.3.77 and the divādi jan of 7.3.79
from homonyms. For 7.3.75 see also the Bālamanoramā on the sūtrapāṭha
reading, https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.75.htm .
-/

def Affix.shMarked : Affix → Bool
  | .shyan | .shap | .sha | .shna => true
  | _ => false

structure Environment where
  affix : Affix
  pada : Pada := .parasmai
  preverb : String := ""
  udit : Bool := false
  divadi : Bool := false
  vedic : Bool := false
  deriving DecidableEq, Repr

def lengthen : Char → Char
  | 'a' => 'ā'
  | 'i' => 'ī'
  | 'u' => 'ū'
  | 'ṛ' => 'ṝ'
  | c => c

def shorten : Char → Char
  | 'ā' => 'a'
  | 'ī' => 'i'
  | 'ū' => 'u'
  | 'ṝ' => 'ṛ'
  | c => c

def Stem.changeVowel (x : Stem) (f : Char → Char) : String :=
  x.left.push (f x.vowel) ++ x.right

def shamEight : List Stem := [
  ⟨"ś", 'a', "m"⟩, ⟨"t", 'a', "m"⟩, ⟨"d", 'a', "m"⟩, ⟨"śr", 'a', "m"⟩,
  ⟨"bhr", 'a', "m"⟩, ⟨"kṣ", 'a', "m"⟩, ⟨"kl", 'a', "m"⟩, ⟨"m", 'a', "d"⟩]

/-- A sample of the kryādi roots from pū through plī. The competing
endpoint of this group is immaterial to the selected entries. See
Kāśikā and Laghusiddhāntakaumudī 693 at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.80.htm . -/
def puSample : List Stem := [
  ⟨"p", 'ū', ""⟩, ⟨"l", 'ū', ""⟩, ⟨"st", 'ṝ', ""⟩, ⟨"k", 'ṝ', ""⟩,
  ⟨"dh", 'ū', ""⟩, ⟨"pl", 'ī', ""⟩]

/-- The overlapping lengthening conditions act once on the same vowel.
In particular klam can reach this operation via either 7.3.74 or 75. -/
def takesLength (x : Stem) (c : Environment) : Bool :=
  (c.affix == .shyan && shamEight.contains x) ||
    x.text == "ṣṭhiv" || x.text == "klam" ||
    (x.text == "cam" && c.preverb == "ā") ||
    (x.text == "kram" && c.pada == .parasmai)

/-- Root output only. For 7.3.77 this is immediately after replacement
of the final consonant by ch, before the further operations yielding cch.
For 7.3.81 mī denotes the root of mīnāti. -/
def markedStem (x : Stem) (c : Environment) : String :=
  let w := x.text
  if takesLength x c then x.changeVowel lengthen
  else if (w == "iṣ" && c.udit) || w == "gam" || w == "yam" then
    x.left.push x.vowel ++ "ch"
  else if w == "jñā" || (w == "jan" && c.divadi) then "jā"
  else if puSample.contains x || (w == "mī" && c.vedic) then x.changeVowel shorten
  else if w == "mid" then x.grade
  else w

/-- A simple vowel-final base at plain jus takes guṇa. Yāsuṭ has its
own ṅit restriction, so that branch is left ungraded. Compare Kāśikā
and Nyāsa at https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.83.htm .
The final-vowel inventory for jus here is i ī u ū ṛ ṝ ḷ a ā.
Other interaction with tense, reduplication, augments, or sandhi is outside
the calculation. -/
def change (x : Stem) (c : Environment) : String :=
  if c.affix.shMarked then markedStem x c
  else if c.affix = .jus ∧ x.right = "" then x.grade
  else x.text

theorem unmarked_unchanged (x : Stem) (c : Environment)
    (hm : c.affix.shMarked = false) (hj : c.affix ≠ .jus) :
    change x c = x.text := by
  simp [change, hm, hj]

-- coverage: 7.3.74 | eight_at_shyan | All eight distinct roots lengthen at śyan, with controls for the group and suffix.
theorem eight_at_shyan :
    shamEight.length = 8 ∧ (shamEight.map Stem.text).Nodup ∧
    shamEight.map (fun x => change x { affix := .shyan }) =
      ["śām", "tām", "dām", "śrām", "bhrām", "kṣām", "klām", "mād"] ∧
    change ⟨"bhr", 'a', "m"⟩ { affix := .shap } = "bhram" ∧
    change ⟨"", 'a', "s"⟩ { affix := .shyan } = "as" := by decide

-- coverage: 7.3.75 | broader_length | Śap lengthens ṣṭhiv, klam and ā-prefixed cam, excluding bare cam and vi-cam.
theorem broader_length :
    change ⟨"ṣṭh", 'i', "v"⟩ { affix := .shap } = "ṣṭhīv" ∧
    change ⟨"kl", 'a', "m"⟩ { affix := .shap } = "klām" ∧
    change ⟨"c", 'a', "m"⟩ { affix := .shap, preverb := "ā" } = "cām" ∧
    change ⟨"c", 'a', "m"⟩ { affix := .shap } = "cam" ∧
    change ⟨"c", 'a', "m"⟩ { affix := .shap, preverb := "vi" } = "cam" := by decide

-- coverage: 7.3.76 | kram_iff | Kram lengthens exactly before a modeled śit suffix with parasmaipada.
theorem kram_iff (a : Affix) (p : Pada) :
    change ⟨"kr", 'a', "m"⟩ { affix := a, pada := p } = "krām" ↔
      a.shMarked = true ∧ p = .parasmai := by
  cases a <;> cases p <;> decide

-- coverage: 7.3.77 | final_ch | Udit iṣ, gam and yam receive final ch, with non-udit and non-śit controls.
theorem final_ch :
    change ⟨"", 'i', "ṣ"⟩ { affix := .sha, udit := true } = "ich" ∧
    change ⟨"g", 'a', "m"⟩ { affix := .shap } = "gach" ∧
    change ⟨"y", 'a', "m"⟩ { affix := .shap } = "yach" ∧
    change ⟨"", 'i', "ṣ"⟩ { affix := .shyan } = "iṣ" ∧
    change ⟨"", 'i', "ṣ"⟩ { affix := .shna } = "iṣ" ∧
    change ⟨"g", 'a', "m"⟩ { affix := .yak } = "gam" := by decide

/-! ### 7.3.78. Ordered correspondences before the thematic a

We use the cited substitutions and normalize to stems including the
following thematic vowel. This avoids deciding which final short a's in
the citation are for pronunciation. The data are for pā ‘drink’, dāṇ
‘give’ and the other specified roots, including sṛ only in rapid motion.
See the Kāśikā, Nyāsa and Tattvabodhinī at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.78.htm .
-/

def themeRoots : List String :=
  ["pā", "ghrā", "dhmā", "sthā", "mnā", "dā", "dṛś", "ṛ", "sṛ", "śad", "sad"]

def substitutions : List String :=
  ["piba", "jighra", "dhama", "tiṣṭha", "mana", "yaccha", "paśya", "ṛccha",
   "dhau", "śīya", "sīda"]

/-- In this particular table the only non-a-final item is dhau.
Its au is realized as āv before a. -/
def thematicA (s : String) : String :=
  match s.toList.reverse with
  | 'u' :: 'a' :: rest => String.mk rest.reverse ++ "āva"
  | 'a' :: _ => s
  | _ => s ++ "a"

/-- Return none when this special prescription is inapplicable. -/
def theme (w : String) (a : Affix) (rapid : Bool) : Option String :=
  if (a == .shap || a == .sha) && (w != "sṛ" || rapid) then
    (substitutions[themeRoots.idxOf w]?).map thematicA
  else none

theorem aligned_lists :
    themeRoots.Nodup ∧ themeRoots.length = substitutions.length ∧
    (substitutions.map thematicA).Nodup := by decide

/-- The equal list lengths matter here. The index assigned to a
missing root must not accidentally select a further substitute. -/
theorem unknown_root (w : String) (a : Affix) (rapid : Bool) (h : w ∉ themeRoots) :
    theme w a rapid = none := by
  unfold theme
  split
  · rw [List.idxOf_eq_length h, aligned_lists.2.1]
    simp
  · rfl

/-- Every recognized and contextually eligible root reaches a
substitution. No unlisted root reaches one. -/
theorem theme_domain (w : String) (a : Affix) (rapid : Bool) :
    (theme w a rapid).isSome = true ↔
      w ∈ themeRoots ∧ (a = .shap ∨ a = .sha) ∧ (w ≠ "sṛ" ∨ rapid = true) := by
  by_cases h : w ∈ themeRoots
  · have hi : themeRoots.idxOf w < substitutions.length := by
      rw [← aligned_lists.2.1]
      exact List.idxOf_lt_length h
    unfold theme
    rw [List.getElem?_eq_getElem hi]
    split <;> simp_all
  · simp [unknown_root w a rapid h, h]

-- coverage: 7.3.78 | thematic_stems | Eleven ordered substitutions at thematic śap or śa, with a rapid-motion constraint on sṛ.
theorem thematic_stems :
    theme "pā" .shap false = some "piba" ∧
    theme "ghrā" .shap false = some "jighra" ∧
    theme "dhmā" .shap false = some "dhama" ∧
    theme "sthā" .shap false = some "tiṣṭha" ∧
    theme "mnā" .shap false = some "mana" ∧
    theme "dā" .shap false = some "yaccha" ∧
    theme "dṛś" .shap false = some "paśya" ∧
    theme "ṛ" .shap false = some "ṛccha" ∧
    theme "sṛ" .shap true = some "dhāva" ∧
    theme "śad" .sha false = some "śīya" ∧
    theme "sad" .sha false = some "sīda" ∧
    theme "sṛ" .shap false = none ∧
    theme "pā" .yak false = none := by decide

-- coverage: 7.3.79 | ja_substitution | Jñā and divādi jan converge to jā before śit with a homonym and suffix control.
theorem ja_substitution :
    change ⟨"jñ", 'ā', ""⟩ { affix := .shna } = "jā" ∧
    change ⟨"j", 'a', "n"⟩ { affix := .shyan, divadi := true } = "jā" ∧
    change ⟨"j", 'a', "n"⟩ { affix := .shyan } = "jan" ∧
    change ⟨"j", 'a', "n"⟩ { affix := .yak, divadi := true } = "jan" := by decide

-- coverage: 7.3.80 | pu_shortening | Six kryādi examples of shortening at śnā across ū, ṝ and ī.
theorem pu_shortening :
    puSample.map (fun x => change x { affix := .shna }) =
      ["pu", "lu", "stṛ", "kṛ", "dhu", "pli"] ∧
    change ⟨"p", 'ū', ""⟩ { affix := .other } = "pū" := by decide

-- coverage: 7.3.81 | vedic_mi | Mī of mīnāti shortens only in the Vedic setting before śnā.
theorem vedic_mi (v : Bool) :
    change ⟨"m", 'ī', ""⟩ { affix := .shna, vedic := v } =
      (if v then "mi" else "mī") ∧
    change ⟨"m", 'ī', ""⟩ { affix := .other, vedic := v } = "mī" := by
  cases v <;> decide

-- coverage: 7.3.82 | mid_iff | Med arises exactly before śit in this inventory, distinguishing śyan from yak.
theorem mid_iff (a : Affix) :
    change ⟨"m", 'i', "d"⟩ { affix := a } = "med" ↔ a.shMarked = true := by
  cases a <;> decide

theorem mid_homophony :
    change ⟨"m", 'i', "d"⟩ { affix := .shyan } ++ "ya" = "medya" ∧
    change ⟨"m", 'i', "d"⟩ { affix := .yak } ++ "ya" = "midya" := by decide

theorem jus_final (l : String) (v : Char) :
    change ⟨l, v, ""⟩ { affix := .jus } = l ++ guna v := by
  simp [change, Affix.shMarked, Stem.grade]

-- coverage: 7.3.83 | jus_grades | Plain jus grades final i, ī, u, ū, ṛ, ṝ and ḷ with arbitrary left context.
theorem jus_grades (l : String) :
    change ⟨l, 'i', ""⟩ { affix := .jus } = l ++ "e" ∧
    change ⟨l, 'ī', ""⟩ { affix := .jus } = l ++ "e" ∧
    change ⟨l, 'u', ""⟩ { affix := .jus } = l ++ "o" ∧
    change ⟨l, 'ū', ""⟩ { affix := .jus } = l ++ "o" ∧
    change ⟨l, 'ṛ', ""⟩ { affix := .jus } = l ++ "ar" ∧
    change ⟨l, 'ṝ', ""⟩ { affix := .jus } = l ++ "ar" ∧
    change ⟨l, 'ḷ', ""⟩ { affix := .jus } = l ++ "al" := by
  exact ⟨jus_final l 'i', jus_final l 'ī', jus_final l 'u', jus_final l 'ū',
    jus_final l 'ṛ', jus_final l 'ṝ', jus_final l 'ḷ'⟩

theorem jus_limits (x : Stem) :
    change x { affix := .jusWithYasut } = x.text ∧
    (x.right ≠ "" → change x { affix := .jus } = x.text) := by
  constructor
  · exact unmarked_unchanged x _ rfl (by decide)
  · intro h
    simp [change, Affix.shMarked, h]

end Panini.Batch.B174
