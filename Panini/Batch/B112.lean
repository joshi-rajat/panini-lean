import Std

/-!
# Aṣṭādhyāyī 5.3.60–79

These operations work on analysed inputs at three different derivational
stages. Spellings use SLP1, with one character per sound. Affix names
distinguish derivations even when their unaccented spellings coincide.
The caller supplies lexical and semantic analyses, including the choice
of a comparison affix. The lists describe local alternatives within the
given window. They omit the option of making no derivative.

Text, inherited terms and numbering follow rows 2221–2240 of
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt
The readings and examples below follow the Kāśikāvṛtti at the cited rules.
-/

namespace Panini.Batch.B112

abbrev Tape := List Char

def isVowel (c : Char) : Bool := "aAiIuUfFxXeEoO".toList.contains c

/-!
## Degree formation

Only the four affixes of 5.3.55 and 5.3.57 are inputs. The substitution
trigger is calculated from the first sound. We stop with the replacement
base, before further grading and sandhi. For vṛddha we trace the jya
branch of 5.3.62 only. The independent alternative of 6.4.157 and the
further changes to unreplaced yuvan are outside this step.

https://sanskritvidya.com/panini/5/3/60
https://sanskritvidya.com/panini/5/3/61
https://sanskritvidya.com/panini/5/3/62
https://sanskritvidya.com/panini/5/3/63
https://sanskritvidya.com/panini/5/3/64
https://sanskritvidya.com/panini/5/3/65
-/

inductive Degree where
  | tamap | isthan | tarap | iyasun
  deriving DecidableEq, Repr

def Degree.material : Degree → String
  | .tamap => "tama"
  | .isthan => "izWa"
  | .tarap => "tara"
  | .iyasun => "Iyas"

def Degree.vocalic (d : Degree) : Bool :=
  isVowel (d.material.toList.headD ' ')

theorem vocalicDegree (d : Degree) :
    d.vocalic = true ↔ d = .isthan ∨ d = .iyasun := by
  cases d <;> decide

inductive Lexeme where
  | prashasya | vrddha | antika | badha | yuvan | alpa | patu
  deriving DecidableEq, Repr

def Lexeme.spelling : Lexeme → String
  | .prashasya => "praSasya"
  | .vrddha => "vfdDa"
  | .antika => "antika"
  | .badha => "bAQa"
  | .yuvan => "yuvan"
  | .alpa => "alpa"
  | .patu => "pawu"

def bases (l : Lexeme) (d : Degree) : List String :=
  if d.vocalic then
    match l with
    | .prashasya => ["Sra", "jya"]
    | .vrddha => ["jya"]
    | .antika => ["neda"]
    | .badha => ["sADa"]
    | .yuvan | .alpa => ["kan", l.spelling]
    | .patu => [l.spelling]
  else [l.spelling]

theorem consonantDegree (l : Lexeme) (d : Degree)
    (h : d = .tarap ∨ d = .tamap) : bases l d = [l.spelling] := by
  rcases h with rfl | rfl <;> rfl

-- coverage: 5.3.60 | shraExactly | Only praśasya admits śra and only before the two vowel-initial degree affixes in this lexicon
theorem shraExactly (l : Lexeme) (d : Degree) :
    "Sra" ∈ bases l d ↔ l = .prashasya ∧ (d = .isthan ∨ d = .iyasun) := by
  cases l <;> cases d <;> decide

-- coverage: 5.3.61 | concurrentJya | Both vowel-initial degrees of praśasya have śra and jya without an unreplaced option
theorem concurrentJya (d : Degree) :
    bases .prashasya d = ["Sra", "jya"] ↔ d = .isthan ∨ d = .iyasun := by
  cases d <;> decide

-- coverage: 5.3.62 | jyaSources | The jya branch extends to vṛddha but śra does not, excluding the separate 6.4.157 branch
theorem jyaSources (l : Lexeme) (d : Degree) :
    ("jya" ∈ bases l d ↔ (l = .prashasya ∨ l = .vrddha) ∧ d.vocalic = true) ∧
    "Sra" ∉ bases .vrddha d := by
  cases l <;> cases d <;> decide

-- coverage: 5.3.63 | orderedReplacements | Antika and bāḍha receive their respective substitutes before either vowel-initial degree affix
theorem orderedReplacements (d : Degree) :
    (bases .antika d = ["neda"] ∧ bases .badha d = ["sADa"]) ↔
      d = .isthan ∨ d = .iyasun := by
  cases d <;> decide

-- coverage: 5.3.64 | optionalKan | Kan and an unchanged alternative occur together exactly for yuvan and alpa before vowel-initial degrees
theorem optionalKan (l : Lexeme) (d : Degree) :
    ("kan" ∈ bases l d ∧ l.spelling ∈ bases l d) ↔
      (l = .yuvan ∨ l = .alpa) ∧ d.vocalic = true := by
  cases l <;> cases d <;> decide

/-- A segmented possessive ending before final consonant changes or mat/vat alternation. -/
inductive Possessive where
  | vini | matup
  deriving DecidableEq, Repr

def Possessive.material : Possessive → Tape
  | .vini => ['v', 'i', 'n']
  | .matup => ['m', 'a', 't']

def possessiveBase (x : Tape) (p : Possessive) (d : Degree) : Tape :=
  if d.vocalic then x else x ++ p.material

-- coverage: 5.3.65 | possessiveLuk | Exactly the two vowel-initial degrees delete the segmented vin or mat and preserve all of the preceding base
theorem possessiveLuk (x : Tape) (p : Possessive) (d : Degree) :
    possessiveBase x p d = x ↔ d = .isthan ∨ d = .iyasun := by
  rw [← vocalicDegree]
  unfold possessiveBase
  split
  · simp_all
  · rename_i h
    have longer : x ++ p.material ≠ x := by
      intro he
      have eq := congrArg List.length he
      cases p <;> simp [Possessive.material] at eq
    simp [longer, h]

theorem possessiveExamples :
    possessiveBase "sraj".toList .vini .isthan = "sraj".toList ∧
    possessiveBase "tvac".toList .matup .iyasun = "tvac".toList ∧
    possessiveBase "sraj".toList .vini .tarap = "srajvin".toList := by decide

/-!
## Praśaṃsā, slight incompleteness and a particular variety

The nominal input retains its suP classification but the string is the
stem exposed after ending removal. A tiṄ input includes its verbal ending.
Outputs concatenate the visible pieces before external inflection and
boundary changes. Exclude the special classes of 5.4.3 and later rules.

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.66.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.67.htm
https://sanskritvidya.com/panini/5/3/68
https://sanskritvidya.com/panini/5/3/69
-/

inductive Ending where
  | sup | tin
  deriving DecidableEq, Repr

inductive Reading where
  | praise | slightShortfall | largeShortfall | particularKind | mannerOnly
  deriving DecidableEq, Repr

inductive Piece where
  | rupap | kalpap | deshya | deshiyar | bahuc | jatiyar
  deriving DecidableEq, Repr

def Piece.attach (x : String) : Piece → String
  | .rupap => x ++ "rUpa"
  | .kalpap => x ++ "kalpa"
  | .deshya => x ++ "deSya"
  | .deshiyar => x ++ "deSIya"
  | .bahuc => "bahu" ++ x
  | .jatiyar => x ++ "jAtIya"

def pieces (h : Ending) : Reading → List Piece
  | .praise => [.rupap]
  | .slightShortfall =>
      [.kalpap, .deshya, .deshiyar] ++ (if h = .sup then [.bahuc] else [])
  | .particularKind => if h = .sup then [.jatiyar] else []
  | .largeShortfall | .mannerOnly => []

def realize (h : Ending) (r : Reading) (x : String) : List (Piece × String) :=
  (pieces h r).map fun p => (p, p.attach x)

-- coverage: 5.3.66 | praiseExactly | Both nominal and finite bases take postposed rūpa precisely for praise in this reading inventory
theorem praiseExactly (h : Ending) (r : Reading) (x : String) :
    (.rupap, x ++ "rUpa") ∈ realize h r x ↔ r = .praise := by
  cases h <;> cases r <;> simp [realize, pieces, Piece.attach]

-- coverage: 5.3.67 | threeApproximations | All three suffixes are available for a slight shortfall on either host class and absent for a large shortfall
theorem threeApproximations (h : Ending) (x : String) :
    (realize h .slightShortfall x).take 3 =
      [(.kalpap, x ++ "kalpa"), (.deshya, x ++ "deSya"), (.deshiyar, x ++ "deSIya")] ∧
    realize h .largeShortfall x = [] := by
  cases h <;> exact ⟨rfl, rfl⟩

-- coverage: 5.3.68 | preposedBahu | Only the nominal slight-shortfall derivation adds a preposed bahu option to the three suffixes
theorem preposedBahu (x : String) :
    realize .sup .slightShortfall x =
      realize .tin .slightShortfall x ++ [(.bahuc, "bahu" ++ x)] ∧
    .bahuc ∉ pieces .tin .slightShortfall := by
  exact ⟨rfl, by decide⟩

-- coverage: 5.3.69 | varietyExactly | Jātīya marks a particular kind on ordinary suP bases, excluding manner alone and finite verbs
theorem varietyExactly (h : Ending) (r : Reading) (x : String) :
    (.jatiyar, x ++ "jAtIya") ∈ realize h r x ↔
      h = .sup ∧ r = .particularKind := by
  cases h <;> cases r <;> simp [realize, pieces, Piece.attach]

theorem approximationsExample :
    (realize .sup .slightShortfall "pawu").map Prod.snd =
      ["pawukalpa", "pawudeSya", "pawudeSIya", "bahupawu"] ∧
    (realize .tin .praise "pacati").map Prod.snd = ["pacatirUpa"] := by decide

/-!
## Ka, akac and their local exceptions

The host is already at the stage where insertion is required. In particular
the choice between a pronominal stem and an inflected word is external.
We exclude the special vārttikas for tūṣṇīm, yuṣmad and asmad. The ṭi
begins with the last vowel. Removing the marker of akac leaves ak. The
k-to-d change affects the old final k of an indeclinable, before optional
utterance-final devoicing.

https://sanskritvidya.com/panini/5/3/70
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.71.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.72.htm
-/

inductive Host where
  | nominal | personName | indeclinable | pronoun | finite
  deriving DecidableEq, Repr

inductive Affix where
  | ka | akac | kan | thac | ghan | ilac
  deriving DecidableEq, Repr

def ordinary : Host → Affix
  | .nominal | .personName => .ka
  | .pronoun | .indeclinable | .finite => .akac

/-- Inherited default only. Subsequent rules may restrict or replace it. -/
def inherited (n : Nat) (h : Host) : List Affix :=
  if 70 < n ∧ n < 96 then [ordinary h] else []

-- coverage: 5.3.70 | defaultScope | In pāda 5.3 the ordinary nominal ka default is available after the heading and stops before 5.3.96
theorem defaultScope (n : Nat) :
    inherited n .nominal = [.ka] ↔ 70 < n ∧ n < 96 := by
  unfold inherited
  split <;> simp_all [ordinary]

def insertAk : Tape → Option Tape
  | [] => none
  | c :: cs =>
    match insertAk cs with
    | some ys => some (c :: ys)
    | none => if isVowel c then some ('a' :: 'k' :: c :: cs) else none

theorem noVowel (cs : Tape) (hc : ∀ c ∈ cs, isVowel c = false) :
    insertAk cs = none := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hh := hc c (by simp)
    have ht := ih (fun z hz => hc z (by simp [hz]))
    simp [insertAk, ht, hh]

-- coverage: 5.3.71 | beforeTi | The akac operation inserts ak before the final vowel and preserves an arbitrary following consonant cluster
theorem beforeTi (xs : Tape) (v : Char) (ys : Tape)
    (hv : isVowel v = true) (hy : ∀ c ∈ ys, isVowel c = false) :
    insertAk (xs ++ v :: ys) = some (xs ++ 'a' :: 'k' :: v :: ys) := by
  induction xs with
  | nil => simp [insertAk, noVowel ys hy, hv]
  | cons c cs ih => simp [insertAk, ih]

theorem akacHost (h : Host) :
    ordinary h = .akac ↔ h = .indeclinable ∨ h = .pronoun ∨ h = .finite := by
  cases h <;> decide

def finalChange (h : Host) (x : Tape) : Tape :=
  if h = .indeclinable ∧ x.getLast? = some 'k' then x.dropLast ++ ['d'] else x

def akac (h : Host) (x : Tape) : Option Tape :=
  if ordinary h = .akac then insertAk (finalChange h x) else none

-- coverage: 5.3.72 | akacFinalK | A final k after the last vowel of an indeclinable becomes d together with insertion of ak
theorem akacFinalK (xs : Tape) (v : Char) (hv : isVowel v = true) :
    akac .indeclinable (xs ++ [v, 'k']) = some (xs ++ ['a', 'k', v, 'd']) := by
  have hc : ∀ c ∈ ['d'], isVowel c = false := by
    intro c hc
    simp at hc
    subst c
    decide
  have step : finalChange .indeclinable (xs ++ [v, 'k']) = xs ++ [v, 'd'] := by
    rw [show xs ++ [v, 'k'] = (xs ++ [v]) ++ ['k'] by simp]
    simp [finalChange]
  unfold akac
  rw [step]
  exact beforeTi xs v ['d'] hv hc

theorem akacExamples :
    akac .indeclinable "Dik".toList = some "Dakid".toList ∧
    akac .indeclinable "pfTak".toList = some "pfTakad".toList ∧
    akac .pronoun "sarve".toList = some "sarvake".toList ∧
    akac .finite "pacati".toList = some "pacataki".toList ∧
    akac .nominal "aSva".toList = none ∧
    insertAk ['k', 't'] = none := by decide

/-!
## Semantic licensing and personal names

For 5.3.73 the thing is recognized but some relevant detail, such as
ownership, is unknown. For 5.3.75 the designation is the *result*.
For 5.3.76–77 separate a direct object of compassion from its means.
In the latter case use the gentle speech and gift examples, excluding
force and division. A personal name for 5.3.78–79 is an *input*.
We count vowel tokens, including a long vowel or diphthong as one.
The model stops at affix selection for ṭhac, ghan and ilac, before
truncation and allomorphy in 5.3.83–84, 7.1.2 and 7.3.50–51.

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.73.htm
https://sanskritvidya.com/panini/5/3/74
https://sanskritvidya.com/panini/5/3/75
https://sanskritvidya.com/panini/5/3/76
https://sanskritvidya.com/panini/5/3/77
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.78.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.79.htm
-/

inductive Means where
  | gentleSpeech | gift | force | division
  deriving DecidableEq, Repr

def Means.kind : Means → Bool
  | .gentleSpeech | .gift => true
  | .force | .division => false

inductive Relation where
  | recipient | instrument (m : Means)
  deriving DecidableEq, Repr

def Relation.licensed : Relation → Bool
  | .recipient => true
  | .instrument m => m.kind

inductive Use where
  | knowledge (kindKnown detailKnown : Bool)
  | disparage (makesName : Bool)
  | compassion (relation : Relation)
  deriving DecidableEq, Repr

def vowelCount (x : Tape) : Nat := (x.filter isVowel).length

def extras (h : Host) (x : Tape) : List Affix :=
  if h = .personName ∧ 2 < vowelCount x then [.thac, .ghan, .ilac] else []

def choices (h : Host) (x : Tape) : Use → List Affix
  | .knowledge k d => if k && !d then inherited 73 h else []
  | .disparage false => inherited 74 h
  | .disparage true => if h = .nominal then [.kan] else []
  | .compassion .recipient => inherited 76 h ++ extras h x
  | .compassion (.instrument m) =>
    if m.kind then inherited 77 h ++ extras h x else []

-- coverage: 5.3.73 | unknownDetail | Recognition with an unknown detail licenses the inherited form, unlike full knowledge or total nonrecognition
theorem unknownDetail (h : Host) (x : Tape) (k d : Bool) :
    ordinary h ∈ choices h x (.knowledge k d) ↔ k = true ∧ d = false := by
  cases k <;> cases d <;> simp [choices, inherited]

-- coverage: 5.3.74 | disparaged | Non-naming disparagement shares the ordinary ka or akac form of partial knowledge even for long names
theorem disparaged (h : Host) (x : Tape) :
    choices h x (.disparage false) = [ordinary h] ∧
    choices h x (.disparage false) = choices h x (.knowledge true false) := by
  exact ⟨rfl, rfl⟩

-- coverage: 5.3.75 | designationBlocksKa | In disparaging designations from an ordinary noun kan replaces ka despite identical unaccented material
theorem designationBlocksKa (x : Tape) :
    choices .nominal x (.disparage true) = [.kan] ∧
    .ka ∉ choices .nominal x (.disparage true) ∧
    .kan ∉ choices .nominal x (.disparage false) := by
  simp [choices, inherited, ordinary]

-- coverage: 5.3.76 | compassionDefault | The direct object of compassion retains its host-specific default even where name alternatives are added
theorem compassionDefault (h : Host) (x : Tape) :
    ordinary h ∈ choices h x (.compassion .recipient) := by
  simp [choices, inherited]

-- coverage: 5.3.77 | compassionByMeans | A compassionate instrument shares the recipient choices for gentle speech and giving only in this four-means model
theorem compassionByMeans (h : Host) (x : Tape) (m : Means) :
    choices h x (.compassion (.instrument m)) = choices h x (.compassion .recipient) ↔
      m = .gentleSpeech ∨ m = .gift := by
  cases m <;> simp [choices, Means.kind, inherited]

theorem compassionChoices (h : Host) (x : Tape) (r : Relation) :
    choices h x (.compassion r) =
      if r.licensed then ordinary h :: extras h x else [] := by
  cases r with
  | recipient => rfl
  | instrument m => cases m <;> rfl

-- coverage: 5.3.78 | thacExactly | Optional ṭhac accompanies ka precisely on personal names with at least three vowels in either licensed compassion context
theorem thacExactly (h : Host) (x : Tape) (r : Relation) :
    (.thac ∈ choices h x (.compassion r) ∧ .ka ∈ choices h x (.compassion r)) ↔
      r.licensed = true ∧ h = .personName ∧ 2 < vowelCount x := by
  rw [compassionChoices]
  cases h <;> cases e : r.licensed <;> simp [ordinary, extras] <;>
    split <;> simp_all

-- coverage: 5.3.79 | sharedAlternatives | Ghan and ilac have the same distribution as ṭhac and preserve both earlier alternatives
theorem sharedAlternatives (h : Host) (x : Tape) (r : Relation) :
    (.ghan ∈ choices h x (.compassion r) ↔ .thac ∈ choices h x (.compassion r)) ∧
    (.ilac ∈ choices h x (.compassion r) ↔
      choices h x (.compassion r) = [.ka, .thac, .ghan, .ilac]) := by
  rw [compassionChoices]
  cases h <;> cases e : r.licensed <;> simp [ordinary, extras] <;>
    split <;> simp_all

/-- Only the ordinary ka, kan and akac branches are spelled out here. -/
def kaForms (h : Host) (x : Tape) (u : Use) : List Tape :=
  (choices h x u).filterMap fun
    | .ka | .kan => some (x ++ ['k', 'a'])
    | .akac => akac h x
    | _ => none

theorem contextualExamples :
    kaForms .nominal "aSva".toList (.knowledge true false) = ["aSvaka".toList] ∧
    kaForms .finite "pacati".toList (.disparage false) = ["pacataki".toList] ∧
    kaForms .nominal "SUdra".toList (.disparage true) = ["SUdraka".toList] ∧
    kaForms .nominal "putra".toList (.compassion .recipient) = ["putraka".toList] ∧
    kaForms .finite "ehi".toList (.compassion (.instrument .gentleSpeech)) =
      ["ehaki".toList] ∧
    kaForms .nominal "tila".toList (.compassion (.instrument .gift)) =
      ["tilaka".toList] := by decide

theorem namesAndBoundaries :
    choices .personName "devadatta".toList (.compassion .recipient) =
      [.ka, .thac, .ghan, .ilac] ∧
    choices .personName "datta".toList (.compassion .recipient) = [.ka] ∧
    choices .nominal "madrabAhu".toList (.compassion .recipient) = [.ka] ∧
    choices .personName "devadatta".toList (.compassion (.instrument .force)) = [] ∧
    vowelCount "vAyudatta".toList = 4 := by decide

end Panini.Batch.B112
