import Std

/-!
# The location of udātta in analysed compounds, 6.2.118–137

Text: rows 2781–2800 of the pinned sūtrapāṭha.
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt

Readings, examples, counterexamples and inherited conditions follow the
Kāśikāvṛtti under each rule at Sanskrit Documents. The heading *inside*
the Kāśikā identifies the rule, since the page navigation can be offset.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.118.htm
through https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.137.htm

Inputs are two lexical stems in lowercase NFC IAST, before sandhi. The caller
supplies a grammatical analysis, including the right member's independent
udātta index when relevant. Indices start at zero and count vowels, so the
two members still have separate nuclei at a boundary like su + aśva.
The result is a local prescription. Silence leaves other accent rules open.
We include the explicit final-accent fallback for 6.2.133. We do not infer
the analysis, produce inflected forms, resolve other accent conflicts or
derive svarita. Each named lexeme has its intended sense. The gaṇas below
are selections where the readings vary or are open-ended.
-/

namespace Panini.Batch.B140

/-- Count Sanskrit ai and au as single nuclei within a member. -/
def nuclei : List Char → Nat
  | [] => 0
  | 'a' :: 'i' :: cs | 'a' :: 'u' :: cs => nuclei cs + 1
  | c :: cs => nuclei cs + (if "aāiīuūṛṝḷḹeo".toList.contains c then 1 else 0)

def syllables (s : String) := nuclei s.toList

inductive Relation where
  | genitive | karmadharaya | other
  deriving DecidableEq, Repr

/-- Designations of the first member. The last two classes separate
ordinary animate referents from things in the genitive rules. -/
inductive Referent where
  | teacher | ruler | officiant | relativeByMarriage | kin | otherAnimate | inanimate
  deriving DecidableEq, Repr

/-- One relevant reading at a time. The standard of comparison in
6.2.127 is the right member. The forest sense belongs to kuṇḍa. -/
inductive Reading where
  | plain | disparagement | standard | mixture | properName | forest | bhagalaSense
  deriving DecidableEq, Repr

structure Tat where
  relation : Relation := .other
  reading : Reading := .plain
  neuterCompound : Bool := false
  masculineFirst : Bool := false
  firstDenotes : Referent := .otherAnimate
  deriving Repr

/-- Dvigu inputs are restricted to the separate numeral test of 6.2.122.
Use tat for the remaining tatpuruṣa analyses, including karmadhāraya. -/
inductive Compound where
  | bahuvrihi (vedic : Bool)
  | avyayibhava
  | dvigu
  | tat (features : Tat)
  | other
  deriving Repr

inductive Target where
  | leftInitial
  | right (index : Nat)
  deriving DecidableEq, Repr

/-- The pratūrti / prapūrti variant of this list is left open. -/
def kratvadi := ["kratu", "dṛśīka", "pratīka", "havya", "bhaga"]
def avyayiEnds := ["kūla", "tīra", "tūla", "mūla", "śālā", "akṣa", "sama"]
def dviguEnds := ["kaṃsa", "mantha", "śūrpa", "pāyya", "kāṇḍa"]

/-- Selected first members for the kanthā exception, with both maḍara
and maḍura. Compare the discussion of the repeated ādi in the Kāśikā.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.125.htm -/
def cihanadi := ["cihaṇa", "maḍara", "maḍura", "vaitula", "paṭatka", "kukkuṭa"]

def disparaged := ["cela", "kheṭa", "kaṭuka", "kāṇḍa"]
def compared := ["cīra"]
def mixed := ["palala", "sūpa", "śāka"]
def named := ["kūla", "sūda", "sthala", "karṣa", "sthalī"]

/-- The six are contiguous across the four preceding lists, starting at
kāṇḍa. Reading this as a new list would miss the overlap of conditions.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.135.htm -/
def six := ((disparaged ++ compared ++ mixed ++ named).drop 3).take 6

/-- Two attested yat forms in 6.2.131 and a selection from 6.2.134.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.131.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.134.htm -/
def vargyadi := ["vargya", "pakṣya"]
def curnadi := ["cūrṇa", "karipa", "kariva", "śākina", "śākaṭa", "drākṣā", "camasī", "caula"]

def byReading : Reading → List String
  | .disparagement => disparaged
  | .standard => compared
  | .mixture => mixed
  | .properName => named
  | .forest => ["kuṇḍa"]
  | _ => []

/-- The designation is semantic, hence e.g. upādhyāya and a teacher's
personal name can both be classed as teacher. Kāśikā on 6.2.133 expressly
returns to final compound accent in the prohibited cases.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.133.htm -/
def putraAccent (t : Tat) : Option Target :=
  if t.masculineFirst then
    match t.firstDenotes with
    | .teacher | .ruler | .officiant | .relativeByMarriage | .kin =>
        some (.right (syllables "putra" - 1))
    | .otherAnimate | .inanimate => some (.right 0)
  else none

/-- The 6.2.130 commentary gives ku-cela and ku-rājya priority under an
earlier rule for indeclinables. We make no local assignment in those cases.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.130.htm -/
def tatTarget (t : Tat) (l r : String) (base : Option Nat) : Option Target :=
  if r = "śālā" then
    if t.neuterCompound then some (.right 0) else none
  else if r = "kanthā" then
    if t.neuterCompound then
      if l ∈ cihanadi then some .leftInitial else some (.right 0)
    else none
  else if r = "putra" then putraAccent t
  else if r ∈ ["cela", "rājya"] ∧ l = "ku" then none
  else if r ∈ ["bhagāla", "kapāla", "nadāla"] ∧ t.reading = .bhagalaSense then
    base.map Target.right
  else if r ∈ byReading t.reading ∨
      (t.relation ≠ .karmadharaya ∧ (r = "rājya" ∨ r ∈ vargyadi)) ∨
      (t.relation = .genitive ∧ t.firstDenotes = .inanimate ∧
        (r ∈ curnadi ∨ r ∈ six)) then some (.right 0)
  else none

def choose (k : Compound) (l r : String) (base : Option Nat := none) : Option Target :=
  match k with
  | .bahuvrihi vedic =>
    if l = "su" ∧ (r ∈ kratvadi ∨ (vedic = true ∧
        ((base = some 0 ∧ syllables r = 2) ∨ r ∈ ["vīra", "vīrya"]))) then
      some (.right 0)
    else none
  | .avyayibhava => if r ∈ avyayiEnds then some (.right 0) else none
  | .dvigu => if r ∈ dviguEnds then some (.right 0) else none
  | .tat t => tatTarget t l r base
  | .other => none

/-- Realize a local target as an index in the combined vowel sequence. -/
def locate (leftSize rightSize : Nat) : Target → Option Nat
  | .leftInitial => if 0 < leftSize then some 0 else none
  | .right i => if i < rightSize then some (leftSize + i) else none

def accent (k : Compound) (l r : String) (base : Option Nat := none) : Option Nat :=
  (choose k l r base).bind (locate (syllables l) (syllables r))

/-- This also applies to arbitrary lexical indices passed in for 6.2.137. -/
theorem accent_in_range (k : Compound) (l r : String) (base : Option Nat) (i : Nat)
    (h : accent k l r base = some i) : i < syllables l + syllables r := by
  unfold accent at h
  cases hc : choose k l r base with
  | none => simp [hc] at h
  | some target =>
    cases target with
    | leftInitial =>
      by_cases hl : 0 < syllables l
      · simp [hc, locate, hl] at h
        omega
      · simp [hc, locate, hl] at h
    | right j =>
      by_cases hr : j < syllables r
      · simp [hc, locate, hr] at h
        omega
      · simp [hc, locate, hr] at h

theorem at_boundary (k : Compound) (l r : String) (base : Option Nat)
    (hc : choose k l r base = some (.right 0)) (hr : 0 < syllables r) :
    accent k l r base = some (syllables l) := by
  simp [accent, hc, locate, hr]

/-! ## Bahuvrīhi with su

6.2.118 is independent of the Vedic filter. 6.2.119 consults both the
original accent and vowel count. The two words in 6.2.120 need neither
an initially accented input nor a derivation of their underlying accent.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.119.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.120.htm
-/

-- coverage: 6.2.118 | suKratvadi | Five selected kratu group stems after su in either register of bahuvrihi
theorem suKratvadi (vedic : Bool) (r : String) (u : Option Nat)
    (hr : r ∈ kratvadi) :
    accent (.bahuvrihi vedic) "su" r u = some 1 := by
  apply at_boundary
  · simp [choose, hr]
  · simp [kratvadi] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

-- coverage: 6.2.119 | vedicDisyllable | A lexical initial udatta and exactly two counted vowels after su in Vedic bahuvrihi
theorem vedicDisyllable (r : String) (h : syllables r = 2) :
    accent (.bahuvrihi true) "su" r (some 0) = some 1 := by
  apply at_boundary
  · simp [choose, h]
  · omega

-- coverage: 6.2.120 | vedicVira | Vedic su compounds with vira or virya bypass the lexical initial accent requirement
theorem vedicVira (r : String) (u : Option Nat) (h : r = "vīra" ∨ r = "vīrya") :
    accent (.bahuvrihi true) "su" r u = some 1 ∧
    accent (.bahuvrihi false) "su" r u = none := by
  constructor
  · apply at_boundary
    · simp [choose, h]
    · rcases h with rfl | rfl <;> decide
  · rcases h with rfl | rfl <;> rfl

example :
    accent (.bahuvrihi false) "su" "kratu" = some 1 ∧
    accent (.bahuvrihi true) "duḥ" "kratu" (some 0) = none ∧
    accent (.bahuvrihi true) "su" "aśva" (some 0) = some 1 ∧
    accent (.bahuvrihi false) "su" "ratha" (some 0) = none ∧
    accent (.bahuvrihi true) "su" "bāhu" (some 1) = none ∧
    accent (.bahuvrihi true) "su" "hiraṇya" (some 0) = none := by decide

/-! ## Changing compound type

The same right word can receive a different analysis in a tatpuruṣa.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.121.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.122.htm
-/

-- coverage: 6.2.121 | avyayiBoundary | The seven avyayibhava endings accent their first vowel independently of left length
theorem avyayiBoundary (l r : String) (h : r ∈ avyayiEnds) :
    accent .avyayibhava l r = some (syllables l) := by
  apply at_boundary
  · simp [choose, h]
  · simp [avyayiEnds] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

-- coverage: 6.2.122 | dviguBoundary | First right vowel for the five specified endings of analysed dvigus
theorem dviguBoundary (l r : String) (h : r ∈ dviguEnds) :
    accent .dvigu l r = some (syllables l) := by
  apply at_boundary
  · simp [choose, h]
  · simp [dviguEnds] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

example :
    accent .avyayibhava "pari" "kūla" = some 2 ∧
    accent .avyayibhava "upa" "kumbha" = none ∧
    accent .dvigu "dvi" "kaṃsa" = some 1 ∧
    accent (.tat { relation := .karmadharaya }) "parama" "kaṃsa" = none := by decide

/-! ## Neuter tatpuruṣa and the competing left accent

Linguistic gender is an input. The model does not derive neuter gender
from 2.4.20 or 2.4.25.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.123.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.124.htm
-/

-- coverage: 6.2.123 | salaNeuter | Neuter versus nonneuter tatpurusa with sala for every left member
theorem salaNeuter (t : Tat) (l : String) :
    accent (.tat { t with neuterCompound := true }) l "śālā" = some (syllables l) ∧
    accent (.tat { t with neuterCompound := false }) l "śālā" = none := by
  exact ⟨rfl, rfl⟩

-- coverage: 6.2.124 | kanthaNeuter | Neuter kantha tatpurusa outside the selected cihana group
theorem kanthaNeuter (t : Tat) (l : String) (h : l ∉ cihanadi) :
    accent (.tat { t with neuterCompound := true }) l "kanthā" = some (syllables l) ∧
    accent (.tat { t with neuterCompound := false }) l "kanthā" = none := by
  refine ⟨?_, rfl⟩
  apply at_boundary
  · change (if l ∈ cihanadi then some Target.leftInitial else some (.right 0)) = _
    exact if_neg h
  · decide

-- coverage: 6.2.125 | cihanaOverride | First vowel of selected first members overrides the kantha accent only in the neuter
theorem cihanaOverride (t : Tat) (l : String) (h : l ∈ cihanadi) :
    accent (.tat { t with neuterCompound := true }) l "kanthā" = some 0 ∧
    accent (.tat { t with neuterCompound := false }) l "kanthā" = none := by
  have hl : 0 < syllables l := by
    simp [cihanadi] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hc : choose (.tat { t with neuterCompound := true }) l "kanthā" =
      some .leftInitial := by
    change (if l ∈ cihanadi then some Target.leftInitial else some (.right 0)) = _
    exact if_pos h
  refine ⟨?_, rfl⟩
  simp [accent, hc, locate, hl]

example :
    accent (.tat { neuterCompound := true }) "sauśami" "kanthā" = some 3 ∧
    accent (.tat { neuterCompound := true }) "cihaṇa" "kanthā" = some 0 ∧
    accent (.bahuvrihi false) "dṛḍha" "śālā" = none := by decide

/-! ## Meaning and grammatical relation

The contrasts here keep the reading separate from the later extension
for genitives. In particular, in 6.2.129 the first member is taken to
denote a person, so 6.2.135 does not independently license kūla.
The Kāśikā includes the feminine sthalī under sthala.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.126.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.127.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.128.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.129.htm
-/

def apposition (reading : Reading) : Compound :=
  .tat { relation := .karmadharaya, reading := reading }

-- coverage: 6.2.126 | disparagementContrast | Four pejorative tatpurusa endings versus their plain uses outside ku compounds
theorem disparagementContrast (l r : String) (hl : l ≠ "ku") (hr : r ∈ disparaged) :
    accent (apposition .disparagement) l r = some (syllables l) ∧
    accent (apposition .plain) l r = none := by
  have hk : ¬ (r ∈ ["cela", "rājya"] ∧ l = "ku") := fun h => hl h.2
  simp only [accent, apposition, choose, tatTarget, if_neg hk]
  simp [disparaged] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

example :
    accent (apposition .disparagement) "putra" "cela" = some 2 ∧
    accent (apposition .disparagement) "nagara" "kheṭa" = some 3 ∧
    accent (apposition .disparagement) "dadhi" "kaṭuka" = some 2 ∧
    accent (apposition .disparagement) "prajā" "kāṇḍa" = some 2 ∧
    accent (apposition .plain) "parama" "cela" = none ∧
    accent (.tat { reading := .disparagement }) "ku" "cela" = none := by decide

-- coverage: 6.2.127 | ciraContrast | Cira as the comparison standard versus literal cira in apposition
theorem ciraContrast (l : String) :
    accent (apposition .standard) l "cīra" = some (syllables l) ∧
    accent (apposition .plain) l "cīra" = none := by
  exact ⟨rfl, rfl⟩

-- coverage: 6.2.128 | mixtureContrast | All three food terms under mixture versus ordinary non-genitive readings
theorem mixtureContrast (l r : String) (h : r ∈ mixed) :
    accent (.tat { reading := .mixture }) l r = some (syllables l) ∧
    accent (.tat {}) l r = none := by
  simp [mixed] at h
  rcases h with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

-- coverage: 6.2.129 | placeNameContrast | Four place-name endings and sthali compared with common uses after an animate genitive
theorem placeNameContrast (l r : String) (h : r ∈ named) :
    accent (.tat { relation := .genitive, reading := .properName }) l r =
      some (syllables l) ∧
    accent (.tat { relation := .genitive }) l r = none := by
  simp [named] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

-- coverage: 6.2.130 | rajyaContrast | Rajya takes initial accent exactly outside karmadharaya among plain non-ku tatpurusas
theorem rajyaContrast (l : String) (rel : Relation) (hl : l ≠ "ku") :
    accent (.tat { relation := rel }) l "rājya" =
      (if rel = .karmadharaya then none else some (syllables l)) := by
  have hk : ¬ ("rājya" ∈ ["cela", "rājya"] ∧ l = "ku") := fun h => hl h.2
  simp only [accent, choose, tatTarget, if_neg hk]
  cases rel <;> rfl

example :
    accent (.tat { relation := .genitive }) "brāhmaṇa" "rājya" = some 3 ∧
    accent (.tat { relation := .genitive }) "kṣatriya" "rājya" = some 3 ∧
    accent (apposition .plain) "parama" "rājya" = none ∧
    accent (.tat {}) "ku" "rājya" = none := by decide

-- coverage: 6.2.131 | vargyaContrast | Vargya and paksya inherit the exclusion of karmadharaya
theorem vargyaContrast (l r : String) (h : r ∈ vargyadi) :
    accent (.tat { relation := .genitive }) l r = some (syllables l) ∧
    accent (apposition .plain) l r = none := by
  simp [vargyadi] at h
  rcases h with rfl | rfl <;> exact ⟨rfl, rfl⟩

/-! ## The putra rule and its prohibition

The referent class of the first word is independent of grammatical gender.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.132.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.133.htm
-/

-- coverage: 6.2.132 | putraGender | Putra after ordinary masculine designations versus a nonmasculine first member
theorem putraGender (l : String) (t : Tat) :
    accent (.tat {t with masculineFirst := true, firstDenotes := .otherAnimate})
      l "putra" = some (syllables l) ∧
    accent (.tat {t with masculineFirst := false}) l "putra" = none := by
  exact ⟨rfl, rfl⟩

-- coverage: 6.2.133 | putraProhibition | Five semantic classes block initial accent of putra and restore compound-final accent
theorem putraProhibition (l : String) (t : Tat) (d : Referent)
    (hd : d ∈ [.teacher, .ruler, .officiant, .relativeByMarriage, .kin]) :
    accent (.tat {t with masculineFirst := true, firstDenotes := d}) l "putra" =
      some (syllables l + syllables "putra" - 1) ∧
    accent (.tat {t with masculineFirst := true, firstDenotes := d}) l "putra" ≠
      some (syllables l) := by
  have h : accent (.tat {t with masculineFirst := true, firstDenotes := d}) l "putra" =
      some (syllables l + 1) := by
    simp at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [h]
  exact ⟨rfl, by simp⟩

example :
    accent (.tat { masculineFirst := true }) "dāmaka" "putra" = some 3 ∧
    accent (.tat {}) "gārgī" "putra" = none ∧
    accent (.tat { masculineFirst := true, firstDenotes := .teacher })
      "upādhyāya" "putra" = some 5 ∧
    accent (.tat { masculineFirst := true, firstDenotes := .ruler })
      "rājan" "putra" = some 3 := by decide

/-! ## Inanimate genitive and the six-word extension

The comparisons hold the ordinary sense fixed to isolate the new route
to udātta. In particular, mudga-sūpa need not receive a mixture reading.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.134.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.135.htm
-/

def inanimateGenitive : Compound :=
  .tat { relation := .genitive, firstDenotes := .inanimate }

-- coverage: 6.2.134 | curnaContrast | Selected curna group words require both genitive relation and inanimate first referent
theorem curnaContrast (l r : String) (h : r ∈ curnadi) :
    accent inanimateGenitive l r = some (syllables l) ∧
    accent (.tat { relation := .genitive }) l r = none ∧
    accent (.tat { firstDenotes := .inanimate }) l r = none := by
  simp [curnadi] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

theorem sixWords :
    six = ["kāṇḍa", "cīra", "palala", "sūpa", "śāka", "kūla"] := by rfl

-- coverage: 6.2.135 | sixExtension | Six derived endings lose the earlier sense restrictions under an inanimate genitive
theorem sixExtension (l r : String) (h : r ∈ six) :
    accent inanimateGenitive l r = some (syllables l) ∧
    accent (.tat { relation := .genitive }) l r = none ∧
    accent (.tat { firstDenotes := .inanimate }) l r = none := by
  simp [sixWords] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

theorem sixBoundaries (l : String) :
    accent inanimateGenitive l "kaṭuka" = none ∧
    accent inanimateGenitive l "sūda" = none := by
  exact ⟨rfl, rfl⟩

example :
    accent inanimateGenitive "mudga" "cūrṇa" = some 2 ∧
    accent (.tat { relation := .genitive }) "matsya" "cūrṇa" = none ∧
    accent inanimateGenitive "darbha" "kāṇḍa" = some 2 ∧
    accent inanimateGenitive "mudga" "sūpa" = some 2 ∧
    accent inanimateGenitive "nadī" "kūla" = some 2 := by decide

/-! ## A meaning restriction and preservation of lexical accent

The Kāśikā treats kuṇḍa in its forest use separately from the ordinary
word and takes bhagāla semantically, illustrating two synonyms as well.
All three examples have an underlying middle udātta.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.136.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.137.htm
-/

-- coverage: 6.2.136 | kundaForest | Kunda denoting a forest versus ordinary kunda even after an inanimate genitive
theorem kundaForest (l : String) :
    accent (.tat { reading := .forest }) l "kuṇḍa" = some (syllables l) ∧
    accent inanimateGenitive l "kuṇḍa" = none := by
  exact ⟨rfl, rfl⟩

-- coverage: 6.2.137 | preserveBhagala | Preserve an input udatta index for bhagala and two synonyms in the specified sense
theorem preserveBhagala (l r : String) (i : Nat)
    (h : r ∈ ["bhagāla", "kapāla", "nadāla"]) (hi : i < syllables r) :
    accent (.tat { reading := .bhagalaSense }) l r (some i) = some (syllables l + i) ∧
    accent (.tat {}) l r (some i) = none := by
  have hc : choose (.tat { reading := .bhagalaSense }) l r (some i) =
      some (.right i) ∧ choose (.tat {}) l r (some i) = none := by
    simp at h
    rcases h with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  simp [accent, hc.1, hc.2, locate, hi]

example :
    accent (.tat { reading := .bhagalaSense }) "kumbhī" "bhagāla" (some 1) = some 3 ∧
    accent (.tat { reading := .bhagalaSense }) "kumbhī" "kapāla" (some 1) = some 3 ∧
    accent (.tat { reading := .bhagalaSense }) "kumbhī" "nadāla" (some 1) = some 3 ∧
    accent (.tat { reading := .bhagalaSense }) "kumbhī" "bhagāla" (some 3) = none := by
  decide

end Panini.Batch.B140
