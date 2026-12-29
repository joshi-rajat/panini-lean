import Std

/-!
# Primary nominal suffixes, Aṣṭādhyāyī 3.3.84–103

Text: https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt
Readings and examples: Kāśikā ad 3.3.84–103, especially pp. 112–114 of
https://www.wilbourhall.org/pdfs/kashika.pdf#page=112
and https://ashtadhyayi.com/kashika/12?scroll=kashika-33094 .
Additional references accompany the affected definitions.

These are local operations on analysed lexical material in normalized IAST.
They test eligibility and compute selected stems, before case inflection.
A failed operation means no result from this fragment. It says nothing
about rival formations elsewhere. No general phonological derivation,
automatic sense disambiguation or global order of rule application is assumed.
-/

namespace Panini.Batch.B053

inductive Affix where
  | ap | ktri | athuc | nang | nan | ki | ktin | kyap | sha | a
  deriving DecidableEq, Repr

inductive Accent where
  | initial | suffix | unmarked
  deriving DecidableEq, Repr

/-- Unmarked means that the computation does not specify accent. -/
structure Form where
  krt : Affix
  stem : String
  tone : Accent := .unmarked
  deriving DecidableEq, Repr

inductive Role where
  | event | agent | patient | instrument | locus
  deriving DecidableEq, Repr

structure Use where
  role : Role
  named : Bool
  deriving DecidableEq, Repr

def action : Use := ⟨.event, false⟩

/-- The inherited uses of 3.3.18–19, for the kārakas represented here.
A name can also denote an event. -/
def eligible (u : Use) : Bool :=
  u.role == .event || (u.named && u.role != .agent)

theorem eligible_exact (u : Use) :
    eligible u = true ↔ u.role = .event ∨ (u.named = true ∧ u.role ≠ .agent) := by
  simp [eligible]

/-! ### 3.3.84–87. Exceptional compounds of han

The instrumental and proximity readings follow the Kāśikā. We choose
the spelling pari before the optional 8.2.22 change. For nimita we use the
equal height and breadth reading, with both measured in common units.
See https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.3.84.htm
and https://sanskritdictionary.com/panini/3-3-87 .
-/

inductive Preverb where
  | pari | upa | sam | ud | ni | other
  deriving DecidableEq, Repr

inductive HanSense where
  | instrument | proximity | group | praise
  | dimensions (height breadth : Nat)
  | other
  deriving DecidableEq, Repr

/-- The two reductions share the initial replacement h → gh.
Only deletion of the medial vowel preserves n. -/
inductive Reduction where
  | removeTail | removeVowel
  deriving DecidableEq, Repr

def hanReduction : Preverb → HanSense → Option Reduction
  | .pari, .instrument => some .removeTail
  | .upa, .proximity => some .removeVowel
  | .sam, .group | .ud, .praise => some .removeTail
  | .ni, .dimensions h b => if h = b then some .removeTail else none
  | _, _ => none

def beforeGh : Preverb → String
  | .pari => "pari"
  | .upa => "upa"
  | .sam => "saṅ"
  | .ud => "ud"
  | .ni => "ni"
  | .other => ""

def han (p : Preverb) (s : HanSense) : Option Form :=
  (hanReduction p s).map fun d =>
    let rest := if d = .removeVowel then "n" else ""
    ⟨.ap, beforeGh p ++ "gh" ++ rest ++ "a", .unmarked⟩

-- coverage: 3.3.84 | pari_instrument | With pari and han, the special ap result parigha is confined to the instrument reading.
theorem pari_instrument (s : HanSense) :
    han .pari s = some ⟨.ap, "parigha", .unmarked⟩ ↔ s = .instrument := by
  cases s <;> simp [han, hanReduction, beforeGh]

-- coverage: 3.3.85 | upa_proximity | Proximity selects upaghna with preserved n, in contrast with the instrument reading.
theorem upa_proximity (s : HanSense) :
    han .upa s = some ⟨.ap, "upaghna", .unmarked⟩ ↔ s = .proximity := by
  cases s <;> simp [han, hanReduction, beforeGh]

-- coverage: 3.3.86 | paired_readings | Group and praise select saṅgha and udgha in their respective compounds, excluding the crossed pairings.
theorem paired_readings (s : HanSense) :
    (han .sam s = some ⟨.ap, "saṅgha", .unmarked⟩ ↔ s = .group) ∧
    (han .ud s = some ⟨.ap, "udgha", .unmarked⟩ ↔ s = .praise) := by
  cases s <;> simp [han, hanReduction, beforeGh]

-- coverage: 3.3.87 | nigha_dimensions | For ni and han in the dimensional reading, nigha requires equal height and breadth.
theorem nigha_dimensions (h b : Nat) :
    han .ni (.dimensions h b) = some ⟨.ap, "nigha", .unmarked⟩ ↔ h = b := by
  by_cases eq : h = b <;> simp [han, hanReduction, beforeGh, eq]

/-! ### 3.3.88–91. Initial markers and the two nasal suffixes

The marker test concerns one possible licence, before lexical exceptions.
Its input is a root citation with the initial marker still present.
The small realization lexicon uses normalized bases. For ktri the secondary
ma of 4.4.20 is compulsory here. No independent ktri noun is generated.
See https://brijs.github.io/ashtadhyayi-explorer/sutra/3.3.88/
and the Kāśikā and Nyāsa at
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.3.89.htm
and https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.3.90.htm .
-/

def markedAffix (u : Use) (citation : List Char) : Option Affix :=
  if eligible u then
    match citation with
    | 'ḍ' :: 'u' :: _ :: _ => some .ktri
    | 'ṭ' :: 'u' :: _ :: _ => some .athuc
    | _ => none
  else none

/-- Only the displayed normalized citation pieces are realized.
The suffixal ma is independent of the kṛt itself. -/
def markedStem (u : Use) (citation : String) (withMa : Bool) : Option Form := do
  let aff ← markedAffix u citation.toList
  let r := String.mk (citation.toList.drop 2)
  match aff, withMa with
  | .ktri, true =>
    let core ← match r with
      | "pac" => some "pak"
      | "vap" => some "up"
      | "kṛ" => some "kṛ"
      | _ => none
    some ⟨aff, core ++ "tri" ++ "ma", .unmarked⟩
  | .athuc, false =>
    let core ← match r with
      | "vep" => some "vep"
      | "śvi" => some "śvay"
      | "kṣu" => some "kṣav"
      | _ => none
    some ⟨aff, core ++ "athu", .unmarked⟩
  | _, _ => none

-- coverage: 3.3.88 | du_ktri | Initial ḍu and a nonempty remainder select ktri under the inherited meaning test. Examples require secondary ma.
theorem du_ktri (u : Use) (c : Char) (cs : List Char) :
    (markedAffix u ('ḍ' :: 'u' :: c :: cs) = some .ktri ↔ eligible u = true) ∧
    markedStem action "ḍukṛ" false = none ∧
    markedStem action "ḍukṛ" true = some ⟨.ktri, "kṛtrima", .unmarked⟩ ∧
    markedStem action "ḍupac" true = some ⟨.ktri, "paktrima", .unmarked⟩ ∧
    markedStem action "ḍuvap" true = some ⟨.ktri, "uptrima", .unmarked⟩ := by
  constructor
  · change (if eligible u then some Affix.ktri else none) = some .ktri ↔ eligible u = true
    cases h : eligible u <;> decide
  · exact ⟨rfl, rfl, rfl, rfl⟩

-- coverage: 3.3.89 | tu_athuc | The initial ṭu marker gives athuc on the same semantic domain, yielding vepathu and two vowel-final examples.
theorem tu_athuc (u : Use) (c : Char) (cs : List Char) :
    (markedAffix u ('ṭ' :: 'u' :: c :: cs) = some .athuc ↔ eligible u = true) ∧
    markedStem action "vep" false = none ∧
    markedStem action "ṭuvep" false = some ⟨.athuc, "vepathu", .unmarked⟩ ∧
    markedStem action "ṭuśvi" false = some ⟨.athuc, "śvayathu", .unmarked⟩ ∧
    markedStem action "ṭukṣu" false = some ⟨.athuc, "kṣavathu", .unmarked⟩ := by
  constructor
  · change (if eligible u then some Affix.athuc else none) = some .athuc ↔ eligible u = true
    cases h : eligible u <;> decide
  · exact ⟨rfl, rfl, rfl, rfl⟩

def nangRoots := ["yaj", "yāc", "yat", "vicch", "pracch", "rakṣ"]

/-- The cch → ś and place assimilations are restricted to the six roots.
The yāc formation here includes the feminine ending. -/
def beforeNasal (r : String) : String :=
  match r.toList.reverse with
  | 'h' :: 'c' :: 'c' :: xs => String.mk xs.reverse ++ "śna"
  | 'j' :: _ => r ++ "ña"
  | 'c' :: _ => r ++ "ñā"
  | 'ṣ' :: _ => r ++ "ṇa"
  | _ => r ++ "na"

/-- The n of nan marks the initial accent, cf. Kāśikā 3.3.91 and 6.1.197.
https://ashtadhyayi.github.io/suutra/3.3/3.3.91/ -/
def nasal (u : Use) (r : String) : Option Form :=
  if eligible u then
    if r ∈ nangRoots then some ⟨.nang, beforeNasal r, .unmarked⟩
    else if r = "svap" then some ⟨.nan, beforeNasal r, .initial⟩
    else none
  else none

-- coverage: 3.3.90 | nang_licence | The six-root naṅ licence requires an event or named nonagent. Stem tests include the two cch reductions.
theorem nang_licence (u : Use) (r : String) :
    ((nasal u r).map Form.krt = some .nang ↔ eligible u = true ∧ r ∈ nangRoots) ∧
    nangRoots.map (fun root => (nasal action root).map Form.stem) =
      [some "yajña", some "yācñā", some "yatna", some "viśna", some "praśna", some "rakṣṇa"] := by
  constructor
  · by_cases e : eligible u = true
    · by_cases m : r ∈ nangRoots
      · simp [nasal, e, m]
      · by_cases s : r = "svap"
        · subst r
          simp [nasal, e, m]
        · simp [nasal, e, m, s]
    · simp [nasal, e]
  · decide

-- coverage: 3.3.91 | nan_licence | Among normalized roots the separate nan branch gives initial-accent svapna only from svap in an eligible use.
theorem nan_licence (u : Use) (r : String) :
    nasal u r = some ⟨.nan, "svapna", .initial⟩ ↔ eligible u = true ∧ r = "svap" := by
  by_cases e : eligible u = true
  · by_cases s : r = "svap"
    · subst r
      simp only [nasal, e, ↓reduceIte, true_and]
      decide
    · by_cases h : r ∈ nangRoots <;> simp [nasal, e, s, h]
  · simp [nasal, e]

/-! ### 3.3.92–93. ki with a ghu root

Use dā 'give' and dhā 'place', against pā 'drink' as control. The input
supplies the grammatical function of a preceding word independently
of the intended meaning of the derivative. Left-hand strings are in
composition form, e.g. jala. No general external sandhi is performed.
See https://brijs.github.io/ashtadhyayi-explorer/sutra/3.3.92/
and the Kāśikā and Nyāsa on 3.3.93 for the object vs locus distinction.
-/

inductive LeftRole where
  | preverb | object | other
  deriving DecidableEq, Repr

def ghuSample (r : String) : Bool := r == "dā" || r == "dhā"

def ki (u : Use) (rel : LeftRole) (left r : String) : Option Form :=
  let ok := match rel with
    | .preverb => eligible u
    | .object => u.role == .locus && u.named
    | .other => false
  if ghuSample r && ok then
    some ⟨.ki, left ++ String.mk r.toList.dropLast ++ "i", .unmarked⟩
  else none

-- coverage: 3.3.92 | preverb_ki | The preverb branch checks both sampled ghu membership and meaning, then removes final ā before i.
theorem preverb_ki (u : Use) (left r : String) :
    ((ki u .preverb left r).isSome = true ↔
      (r = "dā" ∨ r = "dhā") ∧ eligible u = true) ∧
    ki action .preverb "pra" "dā" = some ⟨.ki, "pradi", .unmarked⟩ ∧
    ki action .preverb "pra" "dhā" = some ⟨.ki, "pradhi", .unmarked⟩ ∧
    ki action .preverb "pra" "pā" = none := by
  constructor
  · unfold ki
    dsimp only
    split <;> simp_all [ghuSample]
  · decide

-- coverage: 3.3.93 | object_ki | For a preceding object with dhā, a named locus licenses ki. A named patient and an event do not.
theorem object_ki (u : Use) (left : String) :
    (ki u .object left "dhā" = some ⟨.ki, left ++ "dh" ++ "i", .unmarked⟩ ↔
      u.role = .locus ∧ u.named = true) ∧
    ki ⟨.locus, true⟩ .object "jala" "dhā" = some ⟨.ki, "jaladhi", .unmarked⟩ ∧
    ki ⟨.patient, true⟩ .object "jala" "dhā" = none ∧
    ki action .object "jala" "dhā" = none := by
  constructor
  · have hd : String.mk "dhā".toList.dropLast = "dh" := by decide
    have hg : ghuSample "dhā" = true := by decide
    simp [ki, hg, hd]
  · decide

/-! ### The general feminine licence (94) and two overrides (102–103)

The following structural test is for regular bases outside lexical
exceptions. It assumes valid phoneme sequences, with a digraph such as
bh counted as a single consonant. A short vowel is heavy before a cluster
(1.4.11), a long vowel is heavy unconditionally (1.4.12).
For 103 we include the vārttika restricting it to niṣṭhā seṭ bases.
For 102 we sample derived roots ending in san, kyac or kāmyac only.
See https://avg-sanskrit.org/sutras/3-3-102.html and
https://avg-sanskrit.org/sutras/3-3-103.html .
-/

inductive Sound where
  | short | long | consonant
  deriving DecidableEq, Repr

def cluster : List Sound → Bool
  | .consonant :: .consonant :: _ => true
  | _ => false

def hasGuru : List Sound → Bool
  | [] => false
  | x :: xs => x == .long || (x == .short && cluster xs) || hasGuru xs

theorem guru_in_tail (xs ys : List Sound) (h : hasGuru ys = true) :
    hasGuru (xs ++ ys) = true := by
  induction xs with
  | nil => exact h
  | cons _ _ ih => simp [hasGuru, ih]

theorem guru_in_cluster (xs ys : List Sound) :
    hasGuru (xs ++ .short :: .consonant :: .consonant :: ys) = true := by
  apply guru_in_tail
  rfl

inductive Extension where
  | san | kyac | kamyac
  deriving DecidableEq, Repr

inductive Base where
  | simple (sounds : List Sound) (nisthaSet : Bool)
  | derived (root : String) (extension : Extension)
  deriving DecidableEq, Repr

def selectsA : Base → Bool
  | .derived _ _ => true
  | .simple sounds takesIt =>
      takesIt && hasGuru sounds && (sounds.getLast? == some .consonant)

/-- These suffix choices are before any phonetic changes. -/
def regular (feminine : Bool) (u : Use) (b : Base) : Option Affix :=
  if feminine && eligible u then
    some (if selectsA b then .a else .ktin)
  else none

-- coverage: 3.3.94 | regular_ktin | Exact gender and meaning test for the ktin default in the regular fragment, subject to the two structural overrides.
theorem regular_ktin (f : Bool) (u : Use) (b : Base) :
    regular f u b = some .ktin ↔
    f = true ∧ (u.role = .event ∨ (u.named = true ∧ u.role ≠ .agent)) ∧
      selectsA b = false := by
  rw [← eligible_exact]
  unfold regular
  cases f <;> cases eligible u <;> cases selectsA b <;> decide

-- coverage: 3.3.102 | derived_a | For three sanādi endings, a displaces ktin independently of the original root within the feminine domain.
theorem derived_a (root : String) (ext : Extension) (f : Bool) (u : Use) :
    (regular f u (.derived root ext) = some .a ↔ f = true ∧ eligible u = true) ∧
    regular f u (.derived root ext) ≠ some .ktin := by
  simp [regular, selectsA]

-- coverage: 3.3.103 | heavy_consonant_a | The regular simple-root test requires a guru, final consonant and niṣṭhā seṭ status, with independent controls.
theorem heavy_consonant_a (xs : List Sound) (takesIt : Bool) :
    (regular true action (.simple xs takesIt) = some .a ↔
      takesIt = true ∧ hasGuru xs = true ∧ xs.getLast? = some .consonant) ∧
    -- krīḍ and kuṇḍ have different sources of weight.
    regular true action (.simple [.consonant,.consonant,.long,.consonant] true) = some .a ∧
    regular true action (.simple [.consonant,.short,.consonant,.consonant] true) = some .a ∧
    -- Structural controls for light bhaj, vowel-final nī and aniṭ dīp.
    regular true action (.simple [.consonant,.short,.consonant] true) = some .ktin ∧
    regular true action (.simple [.consonant,.long] true) = some .ktin ∧
    regular true action (.simple [.consonant,.long,.consonant] false) = some .ktin := by
  constructor
  · have ea : eligible action = true := rfl
    simp [regular, ea, selectsA, and_assoc]
  · decide

/-! ### Lexical feminine forms (95–101)

Hereafter gender is fixed to feminine. The arguments are marker-free roots
in the senses of the Kāśikā, with gā for singing and pā for drinking.
The following lookup supplies local alternants before ti, including the
six lexicalized words of 97. For those words we take one analysis apiece
(av, yu, ju, san, hi and the kīrtayati base). We neither choose between
competing etymologies nor infer a productive change from a lexical form.
The tone test addresses unprefixed feminine event nouns.
See the Kāśikā and Nyāsa:
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.95.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.3.96.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.3.97.htm
-/

def tiBase : String → String
  | "sthā" => "sthi"
  | "gā" => "gī"
  | "pā" => "pī"
  | "pac" => "pak"
  | "man" => "ma"
  | "vid" => "vit"
  | "yaj" => "iṣ"
  | "av" => "ū"
  | "yu" => "yū"
  | "ju" => "jū"
  | "san" => "sā"
  | "hi" => "he"
  | "kīrtay" => "kīr"
  | s => s

def tiStem (r : String) : String :=
  let b := tiBase r
  b ++ (if b.toList.getLast? = some 'ṣ' then "ṭi" else "ti")

def protectedRoots := ["sthā", "gā", "pā", "pac"]

/-- Isolate the special event licence against competing aṅ (104, 106).
Other aṅ alternatives such as avasthā are outside this test. -/
def protectedTi (u : Use) (left r : String) : Option Form :=
  if u.role = .event ∧ r ∈ protectedRoots then
    some ⟨.ktin, left ++ tiStem r, .unmarked⟩
  else none

-- coverage: 3.3.95 | protected_ti | Test the event-only ktin licence for four roots, including three prefixed stems. No categorical ban on aṅ.
theorem protected_ti (u : Use) (left r : String) :
    ((protectedTi u left r).isSome = true ↔
      u.role = .event ∧ r ∈ protectedRoots) ∧
    protectedTi action "pra" "sthā" = some ⟨.ktin, "prasthiti", .unmarked⟩ ∧
    protectedTi action "ud" "gā" = some ⟨.ktin, "udgīti", .unmarked⟩ ∧
    protectedTi action "pra" "pā" = some ⟨.ktin, "prapīti", .unmarked⟩ ∧
    protectedTi action "" "pac" = some ⟨.ktin, "pakti", .unmarked⟩ := by
  constructor
  · unfold protectedTi
    split <;> simp_all
  · exact ⟨rfl, rfl, rfl, rfl⟩

def mantraRoots := ["vṛṣ", "iṣ", "pac", "man", "vid", "bhū", "vī", "rā"]
def fixedRoots := ["av", "yu", "ju", "san", "hi", "kīrtay"]

/-- Accent annotation on an existing ktin analysis, not a separate
licence for every possible argument. In particular iṣ has the ordinary
action noun icchā outside the mantra branch considered here. -/
def accentedTi (mantra : Bool) (r : String) : Form :=
  let a := if r ∈ fixedRoots ∨ (mantra = true ∧ r ∈ mantraRoots)
           then Accent.suffix else Accent.initial
  ⟨.ktin, tiStem r, a⟩

-- coverage: 3.3.96 | mantra_accent | Characterize a register-dependent accent shift on feminine event ktin analyses, and check the eight mantra stems.
theorem mantra_accent (r : String) :
    (((accentedTi false r).tone = .initial ∧ (accentedTi true r).tone = .suffix) ↔
      r ∉ fixedRoots ∧ r ∈ mantraRoots) ∧
    mantraRoots.map (fun x => (accentedTi true x).stem) =
      ["vṛṣṭi", "iṣṭi", "pakti", "mati", "vitti", "bhūti", "vīti", "rāti"] ∧
    (accentedTi true "pac").tone = .suffix ∧
    (accentedTi false "pac").tone = .initial := by
  constructor
  · by_cases f : r ∈ fixedRoots <;> by_cases m : r ∈ mantraRoots <;>
      simp [accentedTi, f, m]
  · exact ⟨rfl, rfl, rfl⟩

-- coverage: 3.3.97 | fixed_accent | Exactly the six sampled lexical bases retain suffix accent in both registers, with vowel alternants in their ti forms.
theorem fixed_accent (r : String) :
    (((accentedTi false r).tone = .suffix ∧ (accentedTi true r).tone = .suffix) ↔
      r ∈ fixedRoots) ∧
    fixedRoots.map tiStem = ["ūti", "yūti", "jūti", "sāti", "heti", "kīrti"] := by
  constructor
  · by_cases f : r ∈ fixedRoots <;> simp [accentedTi, f]
  · rfl

/-! ### kyap, śa and their interaction with ktin (98–101)

Here we test the two unprefixed event roots, the nine naming bases
(without additional preverbs), kṛ in the event sense alone, and iṣ
'wish'. Only the displayed instrument controls fall back to other
ktin analyses. We take the Kāśikā's three-way reading of 100. The
realizations are stem shortcuts, including feminine ā. In particular
the short-vowel kyap bases below take t, while the śa formation
of icchā lacks yak. See
https://avg-sanskrit.org/sutras/3-3-98.html
https://avg-sanskrit.org/sutras/3-3-99.html
https://avg-sanskrit.org/sutras/3-3-100.html
https://avg-sanskrit.org/sutras/3-3-101.html .
-/

def eventPair (left r : String) : Bool :=
  (r == "vraj" || r == "yaj") && left == ""

def namingBase (left r : String) : Bool :=
  if r = "aj" then left == "sam"
  else if r = "sad" ∨ r = "pat" then left == "ni"
  else left == "" && ["man", "vid", "su", "śī", "bhṛ", "i"].contains r

def kyapTest (u : Use) (left r : String) : Bool :=
  (u.role == .event && eventPair left r) ||
  (u.named && u.role != .agent && namingBase left r)

def kyapStem (left r : String) : String :=
  let base := match r with
    | "yaj" => "ij"
    | "sad" => "ṣad"
    | "śī" => "śay"
    | x => if x ∈ ["su", "bhṛ", "i", "kṛ"] then x ++ "t" else x
  left ++ base ++ "yā"

def shaForm (base : String) (yak : Bool) : Form :=
  ⟨.sha, base ++ (if yak then "y" else "") ++ "ā", .unmarked⟩

/-- For man and vid we restrict the register contrast of 96 to unnamed
events. In the naming branch of 99, we test non-mantra designations.
This function is only for the lexical examples and controls specified
above, not an algorithm for all feminine derivatives. -/
def feminineForms (u : Use) (mantra : Bool) (left r : String) : List Form :=
  if eligible u then
    if kyapTest u left r then [⟨.kyap, kyapStem left r, .suffix⟩]
    else if left ≠ "" then []
    else if u.role = .event then
      if r = "kṛ" then
        [shaForm "kri" true, ⟨.kyap, kyapStem "" r, .unmarked⟩,
          ⟨.ktin, tiStem r, .unmarked⟩]
      else if r = "iṣ" ∧ mantra = false then [shaForm "icch" false]
      else if r ∈ mantraRoots ∨ r ∈ fixedRoots then [accentedTi mantra r]
      else []
    else if u.role = .instrument ∧ r ∈ ["iṣ", "yaj"] then
      [⟨.ktin, tiStem r, .unmarked⟩]
    else []
  else []

theorem no_agent (n m : Bool) (left r : String) :
    feminineForms ⟨.agent, n⟩ m left r = [] := by
  simp [feminineForms, eligible]

-- coverage: 3.3.98 | event_kyap | Vraj and yaj take suffix-accented kyap for feminine actions. Instrumental yaj gives the ktin control iṣṭi.
theorem event_kyap (u : Use) :
    (kyapTest u "" "vraj" = true ↔ u.role = .event) ∧
    (kyapTest u "" "yaj" = true ↔ u.role = .event) ∧
    feminineForms action false "" "vraj" = [⟨.kyap, "vrajyā", .suffix⟩] ∧
    feminineForms action false "" "yaj" = [⟨.kyap, "ijyā", .suffix⟩] ∧
    feminineForms ⟨.instrument,true⟩ false "" "yaj" = [⟨.ktin, "iṣṭi", .unmarked⟩] := by
  have h (r : String) (e : eventPair "" r = true) (n : namingBase "" r = false) :
      kyapTest u "" r = true ↔ u.role = .event := by
    simp [kyapTest, e, n]
  exact ⟨h _ rfl rfl, h _ rfl rfl, rfl, rfl, rfl⟩

def nameSamples : List (String × String) :=
  [("sam","aj"), ("ni","sad"), ("ni","pat"), ("","man"), ("","vid"),
   ("","su"), ("","śī"), ("","bhṛ"), ("","i")]

-- coverage: 3.3.99 | named_kyap | Prefix and naming restrictions for aj, a nonagent locus, nine name stems, and the unnamed mati contrast.
theorem named_kyap (u : Use) (left : String) :
    (kyapTest u left "aj" = true ↔
      u.named = true ∧ u.role ≠ .agent ∧ left = "sam") ∧
    feminineForms ⟨.locus, true⟩ false "sam" "aj" = [⟨.kyap, "samajyā", .suffix⟩] ∧
    feminineForms action false "" "man" = [⟨.ktin, "mati", .initial⟩] ∧
    nameSamples.map (fun p => kyapTest ⟨.event,true⟩ p.1 p.2) = List.replicate 9 true ∧
    nameSamples.map (fun p => kyapStem p.1 p.2) =
      ["samajyā", "niṣadyā", "nipatyā", "manyā", "vidyā", "sutyā", "śayyā", "bhṛtyā", "ityā"] := by
  constructor
  · have ne : eventPair left "aj" = false := rfl
    have na : namingBase left "aj" = (left == "sam") := rfl
    simp [kyapTest, ne, na, and_assoc]
  · exact ⟨rfl, rfl, rfl, rfl⟩

-- coverage: 3.3.100 | kr_alternatives | For kṛ action nouns the joint licence adds śa and kyap to ktin and yields three distinct stems.
theorem kr_alternatives (named : Bool) :
    let out := feminineForms ⟨.event,named⟩ false "" "kṛ"
    out.map Form.krt = [.sha, .kyap, .ktin] ∧
    out.map Form.stem = ["kriyā", "kṛtyā", "kṛti"] ∧
    (out.map Form.stem).Nodup := by
  have distinct : (["kriyā", "kṛtyā", "kṛti"] : List String).Nodup := by decide
  cases named <;> exact ⟨rfl, rfl, distinct⟩

-- coverage: 3.3.101 | wish_register | Ordinary feminine iṣ action has śa without yak. Mantra action and a named instrument retain different ktin analyses.
theorem wish_register (mantra : Bool) :
    feminineForms action mantra "" "iṣ" =
      (if mantra then [⟨.ktin, "iṣṭi", .suffix⟩] else [⟨.sha, "icchā", .unmarked⟩]) ∧
    feminineForms ⟨.instrument, true⟩ false "" "iṣ" = [⟨.ktin, "iṣṭi", .unmarked⟩] ∧
    shaForm "icch" true ≠ shaForm "icch" false := by
  cases mantra <;> exact ⟨rfl, rfl, by decide⟩

end Panini.Batch.B053
