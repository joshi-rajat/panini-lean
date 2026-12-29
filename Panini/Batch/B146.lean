import Std

/-!
# First-member and stem alternations, Aṣṭādhyāyī 6.3.39–58

Text from the project's pinned sūtrapāṭha. Scope, tests and exclusions follow
the Kāśikāvṛtti on 6.3.34–58, including its restriction to numerals below
one hundred and its distinction between the two derivations of lekha.

* https://sa.wikisource.org/wiki/काशिकावृत्तिः/षष्टोध्यायः
* https://sanskritvidya.com/panini/6/3/39
* https://sanskritvidya.com/panini/6/3/44
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.45.htm
* https://sanskritvidya.com/panini/6/3/50

These are local operations on preanalysed environments. Outputs are the
eligible left stems in normalized IAST, before external sandhi, accent,
further affix operations or inflection. A two-element list records free
choice at the indicated step, with retention first. Lexical semantics,
compound type and affix analyses are inputs. No general parser, full
derivation or exhaustive inventory of supplementary rules is intended.
-/

namespace Panini.Batch.B146

/-! ## Puṃvadbhāva

We restrict to a-stem masculine forms with matching ā or ī feminines
formed on the same trunk. The masculine is attested in this meaning,
ūṅ is absent and 6.3.37–38 do not intervene. The ordinary context here
is the eligible co-referential feminine environment of 6.3.34. The
separate mānin environment comes from 6.3.36. The vṛddhi flag records
causation of an actual vṛddhi by the affix, independently of its class.
-/

inductive FemEnd where
  | longA | longI
  deriving DecidableEq

inductive TaddhitaSense where
  | dyed | materialProduct | other
  deriving DecidableEq

structure Feminine where
  trunk : String
  ending : FemEnd
  secondary : Option TaddhitaSense := none
  vrddhi : Bool := false
  bodyPart : Bool := false
  jati : Bool := false

def Feminine.original (f : Feminine) : String :=
  f.trunk ++ (if f.ending = .longI then "ī" else "ā")

def Feminine.masculine (f : Feminine) : String := f.trunk ++ "a"

inductive PuContext where
  | ordinary | manin | karmadharaya | jatiya | desiya
  deriving DecidableEq

def puStem (f : Feminine) (c : PuContext) : String :=
  if c = .karmadharaya ∨ c = .jatiya ∨ c = .desiya then f.masculine
  else if (f.secondary = some .other ∧ f.vrddhi = true) ∨
      (c ≠ .manin ∧ ((f.bodyPart = true ∧ f.ending = .longI) ∨ f.jati = true))
    then f.original
    else f.masculine

-- coverage: 6.3.39 | vrddhiRestriction | For ordinary paired stems and mānin the taddhita condition spares dye and material senses.
theorem vrddhiRestriction (s : String) (e : FemEnd) (t : Option TaddhitaSense) (v : Bool) :
    let f : Feminine := ⟨s, e, t, v, false, false⟩
    let expected := if v = true ∧ t = some .other then f.original else f.masculine
    puStem f .ordinary = expected ∧ puStem f .manin = expected := by
  simp [puStem, and_comm]

-- coverage: 6.3.40 | bodyPartRestriction | Only ī after a body-part term blocks the ordinary change, with mānin exempt.
theorem bodyPartRestriction (s : String) (e : FemEnd) (b : Bool) :
    let f : Feminine := ⟨s, e, none, false, b, false⟩
    puStem f .ordinary = (if b = true ∧ e = .longI then f.original else s ++ "a") ∧
    puStem f .manin = s ++ "a" := by
  simp [puStem, Feminine.masculine]

-- coverage: 6.3.41 | jatiRestriction | Class terms keep their feminine ending except with mānin when no independent obstacle applies.
theorem jatiRestriction (s : String) (e : FemEnd) (b : Bool) :
    let f : Feminine := ⟨s, e, none, false, b, true⟩
    puStem f .ordinary = f.original ∧ puStem f .manin = s ++ "a" := by
  simp [puStem, Feminine.masculine]

-- coverage: 6.3.42 | puOverride | The three special environments restore the masculine form across all modeled restrictions.
theorem puOverride (f : Feminine) :
    puStem f .karmadharaya = f.trunk ++ "a" ∧ puStem f .jatiya = f.trunk ++ "a" ∧
    puStem f .desiya = f.trunk ++ "a" := by
  simp [puStem, Feminine.masculine]

example : puStem ⟨"māthur", .longI, some .other, true, false, false⟩
    .manin = "māthurī" := by decide

example : puStem ⟨"kāṣāy", .longI, some .dyed, true, false, false⟩
    .ordinary = "kāṣāya" := by decide

example : puStem { trunk := "dīrghakeś", ending := .longI, bodyPart := true }
    .manin = "dīrghakeśa" := by decide

example : puStem { trunk := "kaṭh", ending := .longI, jati := true }
    .ordinary = "kaṭhī" := by decide

/-! ## Shortening

For a stem already ending in ī or ū, another vowel in the trunk suffices
for anekāc. Diphthongs require no separate count in this existence test.
The non-ṅī sample uses nadī ū, excluding kṛn-nadī. For ugit we implement
the Kāśikā's two length alternatives only. The additional puṃvat analysis
and the debate over its precedence are outside this operation.
-/

inductive ShortNext where
  | gh | rupa | kalpa | celat | bruva | gotra | mata | hata | other
  deriving DecidableEq

inductive NadiEnd where
  | ngi (masculineUse ugit : Bool)
  | longU

def hasVowel (s : String) : Bool :=
  s.toList.any fun c => "aāiīuūṛṝḷḹeo".toList.contains c

def lengths (s : String) (e : NadiEnd) (r : ShortNext) : List String :=
  match e with
  | .longU => if r = .other then [s ++ "ū"] else [s ++ "ū", s ++ "u"]
  | .ngi masculineUse ugit =>
      if r = .other then [s ++ "ī"]
      else if ugit = true ∨ hasVowel s = false then [s ++ "ī", s ++ "i"]
      else if masculineUse then [s ++ "i"] else [s ++ "ī"]

-- coverage: 6.3.43 | polysyllabicNgi | Non-ugit polysyllabic ṅī shortens compulsorily in the gh group only with matching masculine usage.
theorem polysyllabicNgi (s : String) (hs : hasVowel s = true)
    (r : ShortNext) (hr : r ≠ .other) :
    lengths s (.ngi true false) r = [s ++ "i"] ∧
    lengths s (.ngi false false) r = [s ++ "ī"] ∧
    lengths s (.ngi true false) .other = [s ++ "ī"] := by
  simp [lengths, hr, hs]

-- coverage: 6.3.44 | residualNadi | Monosyllabic ṅī and the non-ṅī nadī ū sample allow both lengths before the gh group.
theorem residualNadi (s t : String) (hs : hasVowel s = false)
    (r : ShortNext) (hr : r ≠ .other) (m : Bool) :
    lengths s (.ngi m false) r = [s ++ "ī", s ++ "i"] ∧
    lengths t .longU r = [t ++ "ū", t ++ "u"] := by
  simp [lengths, hr, hs]

-- coverage: 6.3.45 | ugitContrast | Marking the base ugit makes length optional even where ordinary ṅī must shorten.
theorem ugitContrast (s : String) (hs : hasVowel s = true)
    (r : ShortNext) (hr : r ≠ .other) :
    lengths s (.ngi true true) r = [s ++ "ī", s ++ "i"] ∧
    lengths s (.ngi true false) r = [s ++ "i"] := by
  simp [lengths, hr, hs]

example : lengths "brāhmaṇ" (.ngi true false) .gh = ["brāhmaṇi"] := by decide
example : lengths "āmalak" (.ngi false false) .gh = ["āmalakī"] := by decide
example : lengths "str" (.ngi false false) .gh = ["strī", "stri"] := by decide
example : lengths "brahmabandh" .longU .gh = ["brahmabandhū", "brahmabandhu"] := by decide
example : lengths "śreyas" (.ngi true true) .gh = ["śreyasī", "śreyasi"] := by decide

/-! ## Mahat and numerals

For literal mahat use referent indices to compare a compound's members.
The output mahā includes contraction of the final a + ā. Supplementary
lexical extensions and secondary senses of mahat are excluded.
-/

inductive MahatNext where
  | member (referent : Nat)
  | jatiya
  | otherSuffix

def mahat (i : Nat) : MahatNext → String
  | .member j => if i = j then "mahā" else "mahat"
  | .jatiya => "mahā"
  | .otherSuffix => "mahat"

-- coverage: 6.3.46 | mahatScope | For literal mahat the contracted stem occurs exactly with a matching referent or jātīya.
theorem mahatScope (i : Nat) (r : MahatNext) :
    mahat i r = "mahā" ↔ r = .member i ∨ r = .jatiya := by
  cases r with
  | member j =>
    by_cases h : i = j
    · subst j
      simp [mahat]
    · simp [mahat, h, Ne.symm h, show "mahat" ≠ "mahā" by decide]
  | jatiya => simp [mahat]
  | otherSuffix => simp [mahat, show "mahat" ≠ "mahā" by decide]

example : mahat 0 (.member 0) ++ "deva" = "mahādeva" := by decide
example : mahat 0 (.member 1) ++ "putra" = "mahatputra" := by decide

/-!
We handle dvi, tri and aṣṭan before decimal multiples of ten. A right
member is encoded as its number of tens, with none for a non-numeral.
The unchanged compound stem aṣṭa already reflects omission of final n.
The output trayas precedes all changes at the s-boundary.
-/

inductive UnitStem where
  | dvi | tri | astan

def UnitStem.basic : UnitStem → String
  | .dvi => "dvi"
  | .tri => "tri"
  | .astan => "aṣṭa"

def UnitStem.alternate : UnitStem → String
  | .dvi => "dvā"
  | .tri => "trayas"
  | .astan => "aṣṭā"

def numeral (u : UnitStem) (bahuvrihi : Bool) : Option Nat → List String
  | none => [u.basic]
  | some k =>
    if bahuvrihi = true ∨ k = 0 ∨ k = 8 ∨ 10 ≤ k then [u.basic]
    else if k < 4 then [u.alternate] else [u.basic, u.alternate]

private theorem earlyTens (u : UnitStem) (k : Nat) (lo : 1 ≤ k) (hi : k < 4) :
    numeral u false (some k) = [u.alternate] := by
  simp [numeral, hi, show k ≠ 0 by omega, show k ≠ 8 by omega, show ¬ 10 ≤ k by omega]

-- coverage: 6.3.47 | twoAndEight | Dvi and aṣṭan take compulsory ā before ten through thirty outside bahuvrīhi.
theorem twoAndEight (k : Nat) (lo : 1 ≤ k) (hi : k < 4) :
    numeral .dvi false (some k) = ["dvā"] ∧
    numeral .astan false (some k) = ["aṣṭā"] :=
  ⟨earlyTens .dvi k lo hi, earlyTens .astan k lo hi⟩

-- coverage: 6.3.48 | threeSubstitution | Tri takes trayas in the early tens and remains tri in the excluded environments.
theorem threeSubstitution (k : Nat) (lo : 1 ≤ k) (hi : k < 4) :
    numeral .tri false (some k) = ["trayas"] ∧
    numeral .tri true (some k) = ["tri"] ∧ numeral .tri false (some 8) = ["tri"] :=
  ⟨earlyTens .tri k lo hi, rfl, rfl⟩

-- coverage: 6.3.49 | choiceInLaterTens | All three units allow precisely two forms from forty to ninety except before eighty.
theorem choiceInLaterTens (u : UnitStem) (k : Nat) (lo : 4 ≤ k) (hi : k < 10)
    (ne : k ≠ 8) :
    numeral u false (some k) = [u.basic, u.alternate] ∧ u.basic ≠ u.alternate := by
  constructor
  · simp [numeral, ne, show k ≠ 0 by omega, Nat.not_le.mpr hi, Nat.not_lt.mpr lo]
  · cases u <;> decide

theorem numeralExclusions (u : UnitStem) (k : Nat) (h : 10 ≤ k) (r : Option Nat) :
    numeral u true r = [u.basic] ∧ numeral u false none = [u.basic] ∧
    numeral u false (some 8) = [u.basic] ∧ numeral u false (some k) = [u.basic] := by
  cases r <;> simp [numeral, h]

example : numeral .dvi false (some 4) = ["dvi", "dvā"] := by decide
example : numeral .tri false (some 5) = ["tri", "trayas"] := by decide
example : numeral .astan false (some 5) = ["aṣṭa", "aṣṭā"] := by decide

/-! ## Hṛdaya and pāda

The distinctions below concern the stems hṛd, pada and pad before any
consonant assimilation or later derivative operations. Only direct affixes
are represented in the affix branches. For lekha the derivational analysis
of the second member is crucial, despite the identical spelling.
-/

inductive LekhaFormation where
  | an | ghan
  deriving DecidableEq

inductive HeartNext where
  | lekha (formation : LekhaFormation)
  | yat | an | lasa | soka | syan | roga | other
  deriving DecidableEq

def heart : HeartNext → List String
  | .lekha .an | .yat | .an | .lasa => ["hṛd"]
  | .soka | .syan | .roga => ["hṛdaya", "hṛd"]
  | _ => ["hṛdaya"]

-- coverage: 6.3.50 | heartCompulsory | Hṛdaya must reduce before aṇ-derived lekha, yat, aṇ and lāsa, excluding ghañ-derived lekha.
theorem heartCompulsory (r : HeartNext) :
    heart r = ["hṛd"] ↔
    r = .lekha .an ∨ r = .yat ∨ r = .an ∨ r = .lasa := by
  cases r with
  | lekha k => cases k <;> decide
  | _ => decide

-- coverage: 6.3.51 | heartChoice | Both the original and hṛd are available exactly before śoka, ṣyañ and roga in this inventory.
theorem heartChoice (r : HeartNext) :
    ("hṛd" ∈ heart r ∧ "hṛdaya" ∈ heart r) ↔
    r = .soka ∨ r = .syan ∨ r = .roga := by
  cases r with
  | lekha k => cases k <;> decide
  | _ => decide

example : heart (.lekha .an) = ["hṛd"] ∧
    heart (.lekha .ghan) = ["hṛdaya"] := by decide

/-!
The sense inventory distinguishes a body part, a quarter of an ṛc, and
a coin fraction. The yat sample contrasts an object piercing the foot
with an object intended for it. Outside the ṛc rule we test substitutions
only for the anatomical sense. Later phonology and the suggested extensions
to ika and niṣka are omitted.
-/

inductive PadaSense where
  | foot | rcQuarter | coinFraction
  deriving DecidableEq

inductive YatUse where
  | pierces | intendedFor
  deriving DecidableEq

inductive PadaNext where
  | aji | ati | ga | upahata
  | yat (use : YatUse)
  | hima | kasin | hati | sas
  | ghosa | misra | sabda | other
  deriving DecidableEq

def padaStems : PadaSense → PadaNext → List String
  | .foot, .aji | .foot, .ati | .foot, .ga | .foot, .upahata => ["pada"]
  | .foot, .yat .pierces | .foot, .hima | .foot, .kasin | .foot, .hati
  | .rcQuarter, .sas => ["pad"]
  | .foot, .ghosa | .foot, .misra | .foot, .sabda => ["pāda", "pad"]
  | _, _ => ["pāda"]

-- coverage: 6.3.52 | vocalicPada | In the foot sense only āji, āti, ga and upahata produce the vowel-final substitute pada.
theorem vocalicPada (r : PadaNext) :
    padaStems .foot r = ["pada"] ↔
    r = .aji ∨ r = .ati ∨ r = .ga ∨ r = .upahata := by
  cases r with
  | yat u => cases u <;> decide
  | _ => decide

-- coverage: 6.3.53 | yatScope | The piercing reading of yat licenses pad on anatomical pāda while the intended-for reading preserves pāda.
theorem yatScope (s : PadaSense) (u : YatUse) :
    padaStems s (.yat u) =
      (if s = .foot ∧ u ≠ .intendedFor then ["pad"] else ["pāda"]) := by
  cases s <;> cases u <;> decide

-- coverage: 6.3.54 | compulsoryPad | Hima, kāṣin and hati exhaust the non-yat compulsory consonant-final substitutions for the foot sample.
theorem compulsoryPad (r : PadaNext) :
    padaStems .foot r = ["pad"] ↔
      r = .yat .pierces ∨ r = .hima ∨ r = .kasin ∨ r = .hati := by
  cases r with
  | yat u => cases u <;> decide
  | _ => decide

-- coverage: 6.3.55 | distributiveQuarter | Before distributive śas the ṛc quarter takes pad while the coin quarter and foot retain pāda.
theorem distributiveQuarter (s : PadaSense) :
    padaStems s .sas = (if s = .rcQuarter then ["pad"] else ["pāda"]) := by
  cases s <;> decide

-- coverage: 6.3.56 | optionalPad | Both pāda and pad occur together only with ghoṣa, miśra or śabda in the anatomical inventory.
theorem optionalPad (r : PadaNext) :
    ("pāda" ∈ padaStems .foot r ∧ "pad" ∈ padaStems .foot r) ↔
    r = .ghosa ∨ r = .misra ∨ r = .sabda := by
  cases r with
  | yat u => cases u <;> decide
  | _ => decide

example : padaStems .foot .ga = ["pada"] ∧ padaStems .foot .hati = ["pad"] ∧
    padaStems .foot (.yat .intendedFor) = ["pāda"] := by decide

/-! ## Udaka

Only udaka on the left is treated. The caller supplies the name reading
of the compound and the normalized second member, if one exists. This
local test stops before the optional contexts of 6.3.59–60.
-/

def water (nameReading : Bool) : Option String → String
  | none => "udaka"
  | some w =>
      if nameReading = true ∨ w ∈ ["peṣam", "vāsa", "vāhana", "dhi"] then "uda"
      else "udaka"

-- coverage: 6.3.57 | nameScope | In names udaka takes uda precisely when a following compound member is present.
theorem nameScope (r : Option String) :
    water true r = "uda" ↔ r ≠ none := by
  cases r <;> simp [water, show "udaka" ≠ "uda" by decide]

-- coverage: 6.3.58 | ordinaryWater | Outside a name only peṣam, vāsa, vāhana and dhi trigger uda in this two-rule fragment.
theorem ordinaryWater (w : String) :
    water false (some w) = "uda" ↔
    w = "peṣam" ∨ w = "vāsa" ∨ w = "vāhana" ∨ w = "dhi" := by
  rw [water]
  split
  next h => exact iff_of_true rfl (by simpa using h)
  next h =>
    apply iff_of_false (by decide)
    intro hw
    apply h
    simpa using hw

example : water true (some "megha") ++ "megha" = "udamegha" ∧
    water false (some "giri") ++ "giri" = "udakagiri" ∧
    water false (some "dhi") ++ "dhi" = "udadhi" := by decide

end Panini.Batch.B146
