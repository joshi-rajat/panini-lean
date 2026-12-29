import Std

/-!
# Restricted śaiṣika derivatives, 4.3.8–27

Source text and inherited words from the project's pinned sūtra list.
The examples, distinctions and exceptions follow the Kāśikāvṛtti on
4.3.8–27, in particular the contrasts at 4.3.9–10, 12–16, 22 and 25–27.

* https://sa.wikisource.org/wiki/काशिकावृत्तिः/चतुर्थोध्यायः
* https://sanskritdictionary.com/panini/4-3-11
* https://ashtadhyayi.github.io/sutra-details/?sutra=4.3.15
* https://sanskritdictionary.com/panini/4-3-22
* https://sanskritdictionary.com/panini/4-3-23
* https://sanskritdictionary.com/panini/4-3-24

We assume a semantically connected expression with a nominated base
and a decision to form a derivative. The caller supplies the reading
and the relevant referent, register or case. Inputs are precomposed
IAST stems, including śvas and the specified forms sāyam, ciram,
prāhṇe and prage. An empty list means no derivation in this fragment.
The birth reading is limited to mathurā, śarad and prāvṛṣ to avoid
generalizing over exceptions beginning at 4.3.28.

Each plan records a grammatical affix and its own boundary operation.
The spelling pass models selected effects of strengthening, loss of
final a/ā, the locative in -e before -tana and assimilation of -m.
Its outputs are unaccented derivative stems, without inflection.
We do not model the full gaṇas, the nakṣatra branch, the extra
vārttika forms, accent assignment, or all competing registers.
For hemanta we follow the Kāśikā on 4.3.22 in applying sarvatra
also to 4.3.21 and retaining regular seasonal aṇ alongside the
special aṇ with deletion.
-/

namespace Panini.Batch.B080

/-- ASCII names for ma, a, aṇ, yañ, vuñ, ṭhañ, ṭhak, ṭhap, eṇya, tyap, ṭyu, ṭyul. -/
inductive Affix where
  | ma | a | aN | yaJ | vuJ | thaJ | thaK | thaP | eNya | tyap | tyu | tyuL
  deriving Repr, DecidableEq

inductive Edit where
  | keep | tuT | dropT
  deriving Repr, DecidableEq

structure Plan where
  affix : Affix
  edit : Edit := .keep
  deriving Repr, DecidableEq

def plain (suffix : Affix) : Plan := { affix := suffix }

inductive Register where
  | ordinary | vedic
  deriving Repr, DecidableEq

inductive Referent where
  | rite | illness | sunshine | devotee | other
  deriving Repr, DecidableEq

inductive SourceCase where
  | locative | genitive | ablative
  deriving Repr, DecidableEq

inductive Reading where
  | middle (fitting : Bool)
  | island (nearSea human : Bool)
  | during (register : Register) (what : Referent)
  | born (source : SourceCase) (asName : Bool)
  deriving Repr, DecidableEq

/-- The -tana alternatives remain distinct even when accents are ignored. -/
def augmentedPair : List Plan := [⟨.tyu, .tuT⟩, ⟨.tyuL, .tuT⟩]

def dayParts : List String := ["pūrvāhṇa", "aparāhṇa"]

def fixedTimes : List String := ["sāyam", "ciram", "prāhṇe", "prage", "divā", "doṣā"]

def simpleTimes : List String := ["māsa", "ardhamāsa"]

def seasonOrJunction : List String :=
  ["sandhivelā", "sandhyā", "grīṣma", "śiśira", "śarad", "vasanta",
   "hemanta", "prāvṛṣ", "varṣā"]

/-- 4.3.11 and 4.3.16 on sample time words. The same seasonal default
is retained by some optional prescriptions and displaced by others. -/
def defaultTime (s : String) : List Plan :=
  if seasonOrJunction.contains s then [plain .aN]
  else if simpleTimes.contains s || dayParts.contains s then [plain .thaJ]
  else []

/-- The two optional affixes at 4.3.15 and 4.2.105 leave the temporal
indeclinable eligible for the 4.3.23 pair on the remaining branch. -/
def timePlans (s : String) (r : Register) (x : Referent) : List Plan :=
  let usual := defaultTime s
  match s with
  | "śarad" =>
    match x with
    | .rite => [plain .thaJ]
    | .illness | .sunshine => plain .thaJ :: usual
    | _ => usual
  | "niśā" | "pradoṣa" => [plain .thaJ, plain .aN]
  | "śvas" => ⟨.thaJ, .tuT⟩ :: plain .tyap :: augmentedPair
  | "prāvṛṣ" => [plain .eNya]
  | "varṣā" => [plain (if r = .vedic then .thaJ else .thaK)]
  | "vasanta" => if r = .vedic then [plain .thaJ] else usual
  | "hemanta" => plain .thaJ :: ⟨.aN, .dropT⟩ :: usual
  | _ =>
    if fixedTimes.contains s then augmentedPair
    else if dayParts.contains s then augmentedPair ++ usual
    else usual

/-- A locative birth reading inherits the applicable affix, unless
4.3.26 or the naming condition of 4.3.27 overrides it. -/
def plans (s : String) : Reading → List Plan
  | .middle fitting =>
      if s = "madhya" then [plain (if fitting then .a else .ma)] else []
  | .island coastal human =>
      if s = "dvīpa" then
        [plain (if coastal then .yaJ else if human then .vuJ else .aN)]
      else []
  | .during r x => timePlans s r x
  | .born c asName =>
      if c ≠ .locative then []
      else match s with
      | "mathurā" => [plain .aN]
      | "prāvṛṣ" => [plain .thaP]
      | "śarad" => if asName then [plain .vuJ] else defaultTime s
      | _ => []

def Affix.strong : Affix → Bool
  | .aN | .yaJ | .vuJ | .thaJ | .thaK => true
  | _ => false

def Affix.segment : Affix → String
  | .ma => "ma"
  | .a | .aN => "a"
  | .yaJ => "ya"
  | .vuJ => "aka"
  | .thaJ | .thaK | .thaP => "ika"
  | .eNya => "eṇya"
  | .tyap => "tya"
  | .tyu | .tyuL => "ana"

/-- First-vowel strengthening on this inventory only. -/
def strengthen : List Char → List Char
  | [] => []
  | 'a' :: cs | 'ā' :: cs => 'ā' :: cs
  | 'i' :: cs | 'ī' :: cs | 'e' :: cs => 'a' :: 'i' :: cs
  | 'u' :: cs | 'ū' :: cs | 'o' :: cs => 'a' :: 'u' :: cs
  | c :: cs => c :: strengthen cs

def strongBase (s : String) : String :=
  if s = "śvas" then "śauvas" else String.mk (strengthen s.data)

def stripFinal (s : String) (letters : List Char) : String :=
  match s.data.reverse with
  | [] => ""
  | c :: cs => if letters.contains c then String.mk cs.reverse else s

/-- 4.3.24 is sampled with a locative source, hence pūrvāhṇe- etc.
The special -m forms have dental n before the added t. -/
def beforeTana (s : String) : String :=
  if dayParts.contains s then stripFinal s ['a'] ++ "e"
  else if s.data.getLast? = some 'm' then stripFinal s ['m'] ++ "n"
  else s

def leftSide (s : String) (p : Plan) : String :=
  match p.affix with
  | .tyu | .tyuL => beforeTana s
  | .ma | .tyap => s
  | _ =>
    let b := if p.affix.strong then strongBase s else s
    let core := stripFinal b ['a', 'ā']
    if p.edit = .dropT then stripFinal core ['t'] else core

def render (s : String) (p : Plan) : String :=
  leftSide s p ++ (if p.edit = .tuT then "t" else "") ++ p.affix.segment

/-- Keep the first occurrence of each unaccented spelling. -/
def forms (s : String) (reading : Reading) : List String :=
  ((plans s reading).map (render s)).eraseDups

/-- Erasing accent loses information for either pair, independently of
the lexical input. Eligibility for the two analyses is decided earlier. -/
theorem spellingCollisions (s : String) :
    render s (plain .thaJ) = render s (plain .thaK) ∧
    render s ⟨.tyu, .tuT⟩ = render s ⟨.tyuL, .tuT⟩ := by
  exact ⟨rfl, rfl⟩

/-- The t of tuṭ goes before the realized suffix, including in the
exceptional -tika derivation from śvas. -/
theorem augmentPosition (s : String) (suffix : Affix) :
    render s ⟨suffix, .tuT⟩ = leftSide s (plain suffix) ++ ("t" ++ suffix.segment) := by
  rw [← String.append_assoc]
  cases suffix <;> rfl

/-- Contrast the two aṇ operations on an arbitrary strengthened core
ending in t. This does not license the special operation on other words. -/
theorem deletionAtBoundary (s core : String)
    (h : stripFinal (strongBase s) ['a', 'ā'] = core ++ "t") :
    render s ⟨.aN, .dropT⟩ = core ++ "a" ∧
    render s (plain .aN) = core ++ "ta" := by
  have strip : stripFinal (core ++ "t") ['t'] = core := by
    unfold stripFinal
    rw [String.data_append, List.reverse_append]
    change String.mk core.data.reverse.reverse = core
    rw [List.reverse_reverse]
  change stripFinal (stripFinal (strongBase s) ['a', 'ā']) ['t'] ++ "" ++ "a" =
      core ++ "a" ∧ stripFinal (strongBase s) ['a', 'ā'] ++ "" ++ "a" = core ++ "ta"
  rw [h, strip, String.append_empty, String.append_empty, String.append_assoc]
  exact ⟨rfl, rfl⟩

/-- The default time classifier alone never augments or deletes. -/
theorem defaultTimeSimple {s : String} {p : Plan} (h : p ∈ defaultTime s) :
    p.edit = .keep ∧ (p.affix = .aN ∨ p.affix = .thaJ) := by
  unfold defaultTime at h
  split at h
  · rw [List.mem_singleton] at h
    subst p
    exact ⟨rfl, Or.inl rfl⟩
  · split at h
    · rw [List.mem_singleton] at h
      subst p
      exact ⟨rfl, Or.inr rfl⟩
    · contradiction

-- coverage: 4.3.8 | ordinaryMiddle | Only madhya licenses ma in the ordinary middle reading, yielding madhyama.
theorem ordinaryMiddle (s : String) :
    (plain .ma ∈ plans s (.middle false) ↔ s = "madhya") ∧
    forms "madhya" (.middle false) = ["madhyama"] := by
  constructor
  · change (plain .ma ∈ (if s = "madhya" then [plain .ma] else []) ↔ s = "madhya")
    split <;> simp_all
  · decide

-- coverage: 4.3.9 | fittingMiddle | On the fitting or well-proportioned reading, a displaces ma with unchanged spelling.
theorem fittingMiddle (fitting : Bool) :
    (plain .a ∈ plans "madhya" (.middle fitting) ↔ fitting = true) ∧
    ("madhyama" ∈ forms "madhya" (.middle fitting) ↔ fitting = false) ∧
    ("madhya" ∈ forms "madhya" (.middle fitting) ↔ fitting = true) := by
  cases fitting <;> decide

-- coverage: 4.3.10 | islandContrast | For dvīpa near the sea, yañ supersedes both the human and nonhuman alternatives.
theorem islandContrast (coastal human : Bool) :
    (plain .yaJ ∈ plans "dvīpa" (.island coastal human) ↔ coastal = true) ∧
    forms "dvīpa" (.island coastal human) =
      [if coastal then "dvaipya" else if human then "dvaipaka" else "dvaipa"] := by
  cases coastal <;> cases human <;> decide

-- coverage: 4.3.11 | monthDerivatives | Time-denoting māsa and ardhamāsa receive ṭhañ and yield two -ika stems.
theorem monthDerivatives (r : Register) (x : Referent) :
    plans "māsa" (.during r x) = [plain .thaJ] ∧
    forms "māsa" (.during r x) = ["māsika"] ∧
    forms "ardhamāsa" (.during r x) = ["ārdhamāsika"] := by
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 4.3.12 | autumnRite | For seasonal śarad, only the śrāddha rite forces ṭhañ, excluding the devotee reading.
theorem autumnRite (x : Referent) :
    (plans "śarad" (.during .ordinary x) = [plain .thaJ] ↔ x = .rite) ∧
    forms "śarad" (.during .ordinary .rite) = ["śāradika"] ∧
    forms "śarad" (.during .ordinary .devotee) = ["śārada"] := by
  cases x <;> decide

-- coverage: 4.3.13 | autumnOptions | Only disease and sunshine yield both the ṭhañ and seasonal aṇ stems in the sample.
theorem autumnOptions (x : Referent) :
    (forms "śarad" (.during .ordinary x) = ["śāradika", "śārada"] ↔
      x = .illness ∨ x = .sunshine) := by
  cases x <;> decide

-- coverage: 4.3.14 | nightOptions | Both niśā and pradoṣa allow ṭhañ and aṇ independently of the 4.3.13 referent restriction.
theorem nightOptions (x : Referent) :
    forms "niśā" (.during .ordinary x) = ["naiśika", "naiśa"] ∧
    forms "pradoṣa" (.during .ordinary x) = ["prādoṣika", "prādoṣa"] := by
  exact ⟨rfl, rfl⟩

-- coverage: 4.3.15 | tomorrowOptions | Śvas augments ṭhañ with tuṭ, with tyap and both -tana analyses available separately.
theorem tomorrowOptions :
    plans "śvas" (.during .ordinary .other) =
      [⟨.thaJ, .tuT⟩, plain .tyap, ⟨.tyu, .tuT⟩, ⟨.tyuL, .tuT⟩] ∧
    forms "śvas" (.during .ordinary .other) =
      ["śauvastika", "śvastya", "śvastana"] ∧
    plain .thaJ ∉ plans "śvas" (.during .ordinary .other) := by decide

-- coverage: 4.3.16 | seasonalDefault | Two sandhivelādi items and two seasons use aṇ instead of generic time ṭhañ.
theorem seasonalDefault (x : Referent) :
    forms "sandhivelā" (.during .ordinary x) = ["sāndhivela"] ∧
    forms "sandhyā" (.during .ordinary x) = ["sāndhya"] ∧
    forms "grīṣma" (.during .ordinary x) = ["graiṣma"] ∧
    forms "śiśira" (.during .ordinary x) = ["śaiśira"] ∧
    plans "grīṣma" (.during .ordinary x) = [plain .aN] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

-- coverage: 4.3.17 | rainCloud | Prāvṛṣ in a non-birth temporal relation replaces seasonal aṇ with eṇya.
theorem rainCloud (r : Register) :
    defaultTime "prāvṛṣ" = [plain .aN] ∧
    plans "prāvṛṣ" (.during r .other) = [plain .eNya] ∧
    forms "prāvṛṣ" (.during r .other) = ["prāvṛṣeṇya"] := by
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 4.3.18 | ordinaryRains | Seasonal varṣā takes ṭhak precisely in the ordinary register and blocks seasonal aṇ.
theorem ordinaryRains (r : Register) :
    (plain .thaK ∈ plans "varṣā" (.during r .other) ↔ r = .ordinary) ∧
    plain .aN ∉ plans "varṣā" (.during r .other) := by
  cases r <;> decide

-- coverage: 4.3.19 | vedicRains | The Vedic ṭhañ replacement differs from ṭhak despite identical unaccented spelling.
theorem vedicRains (r : Register) :
    (plans "varṣā" (.during r .other) = [plain .thaJ] ↔ r = .vedic) ∧
    forms "varṣā" (.during r .other) = ["vārṣika"] := by
  cases r <;> decide

-- coverage: 4.3.20 | springContrast | Vedic vasanta has ṭhañ, while ordinary vasanta has seasonal aṇ and neither loses t.
theorem springContrast (r : Register) :
    forms "vasanta" (.during r .other) =
      [if r = .vedic then "vāsantika" else "vāsanta"] ∧
    (plain .thaJ ∈ plans "vasanta" (.during r .other) ↔ r = .vedic) ∧
    ⟨.aN, .dropT⟩ ∉ plans "vasanta" (.during r .other) := by
  cases r <;> decide

-- coverage: 4.3.21 | winterExtension | On the Kāśikā reading of sarvatra, hemanta has ṭhañ with retained t in either register.
theorem winterExtension (r : Register) :
    plain .thaJ ∈ plans "hemanta" (.during r .other) ∧
    "haimantika" ∈ forms "hemanta" (.during r .other) ∧
    "haimanika" ∉ forms "hemanta" (.during r .other) := by
  cases r <;> decide

-- coverage: 4.3.22 | winterDeletion | Only the special winter aṇ drops t, preserving regular haimanta alongside haimana.
theorem winterDeletion (r : Register) (x : Referent) :
    plans "hemanta" (.during r x) = [plain .thaJ, ⟨.aN, .dropT⟩, plain .aN] ∧
    forms "hemanta" (.during r x) = ["haimantika", "haimana", "haimanta"] := by
  exact ⟨rfl, rfl⟩

-- coverage: 4.3.23 | fixedTimePair | Four specified forms and two time indeclinables have two augmented derivations but one spelling.
theorem fixedTimePair (s : String) (hs : s ∈ fixedTimes) :
    plans s (.during .ordinary .other) = [⟨.tyu, .tuT⟩, ⟨.tyuL, .tuT⟩] ∧
    forms s (.during .ordinary .other) = [beforeTana s ++ "tana"] := by
  simp only [fixedTimes, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem fixedTimeSpellings :
    fixedTimes.map (fun s => forms s (.during .ordinary .other)) =
      [["sāyantana"], ["cirantana"], ["prāhṇetana"], ["pragetana"],
       ["divātana"], ["doṣātana"]] := by decide

-- coverage: 4.3.24 | dayPartOptions | The two locative day parts add both tuṭ alternatives while keeping unaugmented ṭhañ.
theorem dayPartOptions (s : String) (hs : s ∈ dayParts) :
    plans s (.during .ordinary .other) =
      [⟨.tyu, .tuT⟩, ⟨.tyuL, .tuT⟩, plain .thaJ] ∧
    forms s (.during .ordinary .other) =
      (if s = "pūrvāhṇa" then ["pūrvāhṇetana", "paurvāhṇika"]
       else ["aparāhṇetana", "āparāhṇika"]) := by
  simp only [dayParts, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> decide

-- coverage: 4.3.25 | birthLocative | All generated birth readings require a locative source, with Mathurā illustrating inherited aṇ.
theorem birthLocative (s : String) (c : SourceCase) (n : Bool) :
    (plans s (.born c n) ≠ [] → c = .locative) ∧
    (forms "mathurā" (.born c n) = ["māthura"] ↔ c = .locative) := by
  constructor
  · intro h
    cases c with
    | locative => rfl
    | genitive | ablative => exact False.elim (h rfl)
  · cases c <;> cases n <;> decide

-- coverage: 4.3.26 | birthInRains | For locative prāvṛṣ in the birth sense ṭhap replaces the temporal eṇya.
theorem birthInRains (n : Bool) :
    plans "prāvṛṣ" (.born .locative n) = [plain .thaP] ∧
    forms "prāvṛṣ" (.born .locative n) = ["prāvṛṣika"] ∧
    plain .eNya ∉ plans "prāvṛṣ" (.born .locative n) := by
  cases n <;> decide

-- coverage: 4.3.27 | namedAutumnBirth | Only a locative birth designation licenses vuñ for śarad, otherwise the generic birth stem is śārada.
theorem namedAutumnBirth (c : SourceCase) (n : Bool) :
    (plain .vuJ ∈ plans "śarad" (.born c n) ↔ c = .locative ∧ n = true) ∧
    ("śāradaka" ∈ forms "śarad" (.born c n) ↔ c = .locative ∧ n = true) ∧
    ("śārada" ∈ forms "śarad" (.born c n) ↔ c = .locative ∧ n = false) := by
  cases c <;> cases n <;> decide

end Panini.Batch.B080
