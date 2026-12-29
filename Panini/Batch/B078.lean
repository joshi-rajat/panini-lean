import Std

/-!
# Śaiṣika affixes, Aṣṭādhyāyī 4.2.113–132

These are local decisions on an already licensed śaiṣika derivation. Inputs
are stems in SLP1 (one character per sound), disambiguated in their lexical,
geographic and referential context. Lists of affixes are alternatives before
it-removal, accent or inflection. The functions separate the domains of
gotra, personal expressions, villages, countries and other special names.
Each assumes no competing special provision outside the rules it tests.
In particular this does not resolve all gaṇa overlaps or later rules.

Text in the pinned data, entries 1541–1560
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt

Readings and examples follow the Kāśikā ad 4.2.112–134
https://sa.wikisource.org/wiki/काशिका/चतुर्थोऽध्यायः/द्वितीयः_पादः
For vṛddha see the Kāśikā ad 1.1.73–75
https://sa.wikisource.org/wiki/काशिका/प्रथमोऽध्यायः/प्रथमः_पादः
-/

namespace Panini.Batch.B078

abbrev Stem := List Char

inductive Affix where
  | aN | cha | Thak | chas | ThaY | YiTha | vuY | kan
  deriving DecidableEq, Repr

inductive Area where
  | nonPlace | eastern | otherPlace
  deriving DecidableEq, Repr

def vowels (w : Stem) : Stem :=
  w.filter fun c => "aAiIuUfFxXeEoO".toList.contains c

/-- For ordinary stems test the first vowel for ā, ai, au. Eastern
place names also allow e and o. Optional name designations are excluded. -/
def vrddha (w : Stem) (a : Area) : Bool :=
  let v := (vowels w).head?
  decide (v ∈ [some 'A', some 'E', some 'O'] ∨
    (a = .eastern ∧ v ∈ [some 'e', some 'o']))

def basic (w : Stem) (a : Area) : List Affix :=
  if vrddha w a then [.cha] else [.aN]

inductive Clan where
  | eastern | bharata | other
  deriving DecidableEq, Repr

/-- The input is an iñ-derived gotra stem, already in the domain of 4.2.112.
The prohibition removes its special aṇ and reopens ordinary selection. -/
def gotra (w : Stem) (c : Clan) : List Affix :=
  if (vowels w).length = 2 ∧ c ≠ .other then basic w .nonPlace else [.aN]

-- coverage: 4.2.113 | gotraCha | Block 4.2.112 on eastern or Bharata iñ-gotras of two vowels and return to ordinary selection.
theorem gotraCha (w : Stem) (c : Clan) :
    .cha ∈ gotra w c ↔
      (vowels w).length = 2 ∧ (c = .eastern ∨ c = .bharata) ∧
      vrddha w .nonPlace = true := by
  cases c <;> by_cases h : (vowels w).length = 2 <;>
    cases hv : vrddha w .nonPlace <;> simp [gotra, basic, h, hv]

-- coverage: 4.2.114 | ordinaryCha | First-vowel selection of cha versus aṇ for ordinary stems including eastern place names.
theorem ordinaryCha (w : Stem) (a : Area) :
    .cha ∈ basic w a ↔
      (vowels w).head? ∈ [some 'A', some 'E', some 'O'] ∨
      (a = .eastern ∧ (vowels w).head? ∈ [some 'e', some 'o']) := by
  unfold basic
  split <;> simp_all only [vrddha, decide_eq_true_eq, List.mem_singleton,
    not_false_eq_true, reduceCtorEq, iff_true, iff_false]

/-- Tyadādi status (1.1.74) is independent of the first vowel. Distinguish
the honorific bhavat from the homographic participle. -/
def personal (w : Stem) (tyadadi : Bool) : List Affix :=
  if tyadadi then
    if w = "Bavat".toList then [.Thak, .chas] else [.cha]
  else basic w .nonPlace

-- coverage: 4.2.115 | bhavatPair | Both special affixes require tyadādi bhavat and exclude the participle.
theorem bhavatPair (w : Stem) (t : Bool) :
    personal w t = [.Thak, .chas] ↔ t = true ∧ w = "Bavat".toList := by
  cases t with
  | false => cases hv : vrddha w .nonPlace <;> simp [personal, basic, hv]
  | true => by_cases h : w = "Bavat".toList <;> simp [personal, h]

theorem gotraAndPersonalExamples :
    gotra "pENgi".toList .eastern = [.cha] ∧
    gotra "dAkzi".toList .other = [.aN] ∧
    gotra "pAnnAgAri".toList .eastern = [.aN] ∧
    personal "Bavat".toList true = [.Thak, .chas] ∧
    personal "Bavat".toList false = [.aN] ∧
    basic "SAlA".toList .nonPlace = [.cha] := by decide

/-!
## The paired ṭhañ and ñiṭha

4.2.116–118. We use three place entries from Kāśyādi. Cedi illustrates
the force of express listing. Devadatta has the geographic qualification
given in the commentary. A village in Uśīnara must itself be a Vāhīka
village for the relaxation below. The village tests exclude Kāśyādi.
-/

def kasyadi (w : Stem) (a : Area) : List Affix :=
  if a ≠ .nonPlace ∧ (w ∈ ["kASI".toList, "cedi".toList] ∨
      (w = "devadatta".toList ∧ vrddha w a = true)) then [.ThaY, .YiTha]
  else basic w a

-- coverage: 4.2.116 | devadattaPlace | Restricted Kāśyādi sample with Devadatta sensitive to eastern designation.
theorem devadattaPlace (a : Area) :
    (kasyadi "devadatta".toList a = [.ThaY, .YiTha] ↔ a = .eastern) ∧
    (kasyadi "kASI".toList a = [.ThaY, .YiTha] ↔ a ≠ .nonPlace) ∧
    (kasyadi "cedi".toList a = [.ThaY, .YiTha] ↔ a ≠ .nonPlace) := by
  cases a <;> decide

def village (w : Stem) (vahika usinara : Bool) : List Affix :=
  if vrddha w .otherPlace && vahika then
    [.ThaY, .YiTha] ++ (if usinara then [.cha] else [])
  else basic w .otherPlace

-- coverage: 4.2.117 | villagePair | Ṭhañ and ñiṭha occur together exactly for vṛddha Vāhīka villages outside the named gaṇa.
theorem villagePair (w : Stem) (v u : Bool) :
    (.ThaY ∈ village w v u ∧ .YiTha ∈ village w v u) ↔
      vrddha w .otherPlace = true ∧ v = true := by
  cases v <;> cases u <;> cases hv : vrddha w .otherPlace <;>
    simp [village, basic, hv]

-- coverage: 4.2.118 | villageOptional | Uśīnara restores the ordinary cha alongside both village alternatives.
theorem villageOptional (w : Stem) (v u : Bool) :
    (.cha ∈ village w v u ∧ .ThaY ∈ village w v u) ↔
      vrddha w .otherPlace = true ∧ v = true ∧ u = true := by
  cases v <;> cases u <;> cases hv : vrddha w .otherPlace <;>
    simp [village, basic, hv]

theorem villageExamples :
    village "SAkala".toList true false = [.ThaY, .YiTha] ∧
    village "sOdarSana".toList true true = [.ThaY, .YiTha, .cha] ∧
    village "devadatta".toList true false = [.aN] ∧
    village "sOdarSana".toList false true = [.cha] := by decide

/-!
## Place names, 4.2.119–123

4.2.120 is a restriction on 4.2.119 in the east. The following vuñ rules
resume vṛddha and deśa but drop the requirement of final u/ū. Desert
denotation is semantic. The upadhā is the penultimate *sound*.
-/

def uForm (w : Stem) (a : Area) : List Affix :=
  if a ≠ .nonPlace ∧ w.getLast? ∈ [some 'u', some 'U'] ∧
    (a ≠ .eastern ∨ vrddha w a = true) then [.ThaY]
  else basic w a

theorem uFormIff (w : Stem) (a : Area) :
    .ThaY ∈ uForm w a ↔ a ≠ .nonPlace ∧ w.getLast? ∈ [some 'u', some 'U'] ∧
      (a ≠ .eastern ∨ vrddha w a = true) := by
  unfold uForm
  split
  · simp_all
  · unfold basic
    split <;> simp_all

-- coverage: 4.2.119 | uPlace | Non-eastern names ending in u or ū select ṭhañ without a vṛddha requirement.
theorem uPlace (w : Stem) :
    (.ThaY ∈ uForm w .otherPlace ↔ w.getLast? = some 'u' ∨ w.getLast? = some 'U') ∧
    .ThaY ∉ uForm w .nonPlace := by
  simp [uFormIff]

-- coverage: 4.2.120 | easternU | On eastern place names the u or ū ending and vṛddha must coincide.
theorem easternU (w : Stem) :
    .ThaY ∈ uForm w .eastern ↔
      (w.getLast? = some 'u' ∨ w.getLast? = some 'U') ∧ vrddha w .eastern = true := by
  simp [uFormIff]

def upadha (w : Stem) : Option Char := w.reverse[1]?

theorem penultimate (p : Stem) (x y : Char) :
    upadha (p ++ [x, y]) = some x := by simp [upadha]

def landscape (w : Stem) (a : Area) (desert : Bool) : List Affix :=
  if a ≠ .nonPlace ∧ vrddha w a = true ∧
    (desert = true ∨ upadha w = some 'y' ∨
     "prasTa".toList <:+ w ∨ "pura".toList <:+ w ∨ "vaha".toList <:+ w ∨
     (a = .eastern ∧ (upadha w = some 'r' ∨ w.getLast? = some 'I'))) then [.vuY]
  else uForm w a

-- coverage: 4.2.121 | desertOrY | Compute penultimate y or accept desert denotation for vṛddha place names.
theorem desertOrY (w : Stem) (a : Area) (d : Bool)
    (ha : a ≠ .nonPlace) (hv : vrddha w a = true)
    (h : d = true ∨ ∃ p z, w = p ++ ['y', z]) :
    landscape w a d = [.vuY] := by
  unfold landscape
  apply if_pos
  refine ⟨ha, hv, ?_⟩
  rcases h with h | ⟨p, z, rfl⟩
  · exact .inl h
  · exact .inr (.inl (penultimate p 'y' z))

-- coverage: 4.2.122 | threeEndings | Arbitrary preceding material before prastha, pura or vaha without the eastern restriction.
theorem threeEndings (p e : Stem) (a : Area) (d : Bool)
    (ha : a ≠ .nonPlace) (hv : vrddha (p ++ e) a = true)
    (he : e ∈ ["prasTa".toList, "pura".toList, "vaha".toList]) :
    landscape (p ++ e) a d = [.vuY] := by
  unfold landscape
  apply if_pos
  refine ⟨ha, hv, .inr (.inr ?_)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact .inl ⟨p, rfl⟩
  · exact .inr (.inl ⟨p, rfl⟩)
  · exact .inr (.inr (.inl ⟨p, rfl⟩))

-- coverage: 4.2.123 | easternRorI | Eastern vṛddha names with penultimate r or final long ī select vuñ.
theorem easternRorI (w : Stem) (d : Bool) (hv : vrddha w .eastern = true)
    (h : (∃ p z, w = p ++ ['r', z]) ∨ (∃ p, w = p ++ ['I'])) :
    landscape w .eastern d = [.vuY] := by
  unfold landscape
  apply if_pos
  refine ⟨by decide, hv, .inr (.inr (.inr (.inr (.inr ⟨rfl, ?_⟩))))⟩
  rcases h with ⟨p, z, rfl⟩ | ⟨p, rfl⟩
  · exact .inl (penultimate p 'r' z)
  · exact .inr (by simp)

/-- The changes of geographic or grammatical context in these tests
and below include counterfactual inputs to isolate the conditions. -/
theorem placeExamples :
    uForm "mallavAstu".toList .eastern = [.aN] ∧
    uForm "nApitavAstu".toList .eastern = [.ThaY] ∧
    uForm "pawu".toList .nonPlace = [.aN] ∧
    landscape "kAmpilya".toList .otherPlace false = [.vuY] ∧
    landscape "nAndIpura".toList .otherPlace false = [.vuY] ∧
    landscape "kAkandI".toList .eastern false = [.vuY] ∧
    landscape "kAkandI".toList .otherPlace false = [.cha] := by decide

/-!
## Janapada and its boundary, 4.2.124–125

A boundary in the relevant sense is itself a country. A border
village is excluded. A plural arising through ekaśeṣa is incidental.
These inputs exclude the independent landscape grounds for vuñ.
-/

inductive Territory where
  | country | boundaryCountry | village
  deriving DecidableEq, Repr

inductive NumberUse where
  | lexicalPlural | incidentalPlural | ordinary
  deriving DecidableEq, Repr

def district (w : Stem) (a : Area) (k : Territory) (n : NumberUse) : List Affix :=
  if a ≠ .nonPlace ∧ k ≠ .village ∧
      (vrddha w a = true ∨ n = .lexicalPlural) then [.vuY]
  else uForm w a

theorem noVuFromU (w : Stem) (a : Area) : .vuY ∉ uForm w a := by
  unfold uForm
  split
  · simp
  · unfold basic
    split <;> simp

/-- All three topographic provisions require both inherited conditions. -/
theorem landscapeBoundary (w : Stem) (a : Area) (d : Bool)
    (h : a = .nonPlace ∨ vrddha w a = false) :
    .vuY ∉ landscape w a d := by
  unfold landscape
  split
  · rename_i hgate
    rcases h with h | h
    · exact (hgate.1 h).elim
    · exact (Bool.false_ne_true (h.symm.trans hgate.2.1)).elim
  · exact noVuFromU w a

theorem districtIff (w : Stem) (a : Area) (k : Territory) (n : NumberUse) :
    .vuY ∈ district w a k n ↔ a ≠ .nonPlace ∧ k ≠ .village ∧
      (vrddha w a = true ∨ n = .lexicalPlural) := by
  unfold district
  split <;> simp_all [noVuFromU]

-- coverage: 4.2.124 | vrddhaDistrict | A vṛddha janapada or boundary country licenses vuñ irrespective of number, excluding villages.
theorem vrddhaDistrict (w : Stem) (a : Area) (k : Territory) (n : NumberUse)
    (ha : a ≠ .nonPlace) (hv : vrddha w a = true) :
    .vuY ∈ district w a k n ↔ k = .country ∨ k = .boundaryCountry := by
  cases k <;> simp [districtIff, ha, hv]

-- coverage: 4.2.125 | pluralDistrict | For a non-vṛddha janapada, only a lexically plural name gains vuñ under this extension.
theorem pluralDistrict (w : Stem) (a : Area) (k : Territory) (n : NumberUse)
    (ha : a ≠ .nonPlace) (hk : k ≠ .village) (hv : vrddha w a = false) :
    .vuY ∈ district w a k n ↔ n = .lexicalPlural := by
  simp [districtIff, ha, hk, hv]

theorem districtExamples :
    district "aNga".toList .eastern .country .lexicalPlural = [.vuY] ∧
    district "aNga".toList .eastern .country .incidentalPlural = [.aN] ∧
    district "SyAmAyana".toList .otherPlace .boundaryCountry .ordinary = [.vuY] ∧
    district "SyAmAyana".toList .otherPlace .village .ordinary = [.cha] := by decide

/-!
## Independent grounds for vuñ, 4.2.126–129

An optional result here records whether this group supplies an affix. A
missing result leaves other provisions open. Compound members are supplied
after segmentation. An unsegmented word and a form with the prefix bahuc
are both singletons. We follow the pinned varta reading (normalizing
gemination after r) and the Bālamanoramā's fourth example. The Kāśikā
instead reads garta. The Nyāsa explains the need for a true second member.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.126.htm
-/

def compound (parts : List Stem) (a : Area) : Option Affix :=
  if a ≠ .nonPlace ∧ 2 ≤ parts.length ∧
    parts.getLast? ∈ [some "kacCa".toList, some "agni".toList,
      some "vaktra".toList, some "varta".toList] then some .vuY
  else none

-- coverage: 4.2.126 | compoundLast | Require a preceding member and a listed final member in a place compound, using the pinned varta reading.
theorem compoundLast (p : List Stem) (e : Stem) (a : Area) (hp : p ≠ []) :
    compound (p ++ [e]) a = some .vuY ↔ a ≠ .nonPlace ∧
      e ∈ ["kacCa".toList, "agni".toList, "vaktra".toList, "varta".toList] := by
  have hl : 2 ≤ (p ++ [e]).length := by
    cases p with
    | nil => contradiction
    | cons => simp only [List.length_append, List.length_cons, List.length_nil]; omega
  simp only [compound, hl, true_and]
  simp
  intro _
  simp only [Decidable.or_iff_not_imp_left]

theorem compoundNeedsTwo (e : Stem) (a : Area) : compound [e] a = none := by
  simp [compound]

theorem compoundExamples :
    compound ["dAru".toList, "kacCa".toList] .otherPlace = some .vuY ∧
    compound ["kARqa".toList, "agni".toList] .otherPlace = some .vuY ∧
    compound ["bahukacCa".toList] .otherPlace = none ∧
    compound ["dAru".toList, "kacCa".toList] .nonPlace = none := by decide

inductive Referent where
  | human | ship | other
  deriving DecidableEq, Repr

inductive Evaluation where
  | censure | expertise | neutral
  deriving DecidableEq, Repr

/-- Two ordinary Dhūmādi entries and the gaṇa qualification on samudra.
The common nouns nagara and araṇya use their sūtra meanings only. We
exclude the extra vārttika cases of 4.2.129 and proper-noun Nagara. -/
def lexical (w : Stem) (a : Area) (r : Referent) (e : Evaluation) : Option Affix :=
  if (w ∈ ["DUma".toList, "sAketa".toList] ∧ a ≠ .nonPlace) ∨
      (w = "samudra".toList ∧ r ∈ [.ship, .human]) ∨
      (w = "nagara".toList ∧ e ∈ [.censure, .expertise]) ∨
      (w = "araRya".toList ∧ r = .human) then some .vuY
  else none

-- coverage: 4.2.127 | dhumadiSample | Place use for Dhūma and Sāketa, plus the ship or human restriction on samudra.
theorem dhumadiSample (a : Area) (r : Referent) (e : Evaluation) :
    (lexical "DUma".toList a r e = some .vuY ↔ a ≠ .nonPlace) ∧
    (lexical "sAketa".toList a r e = some .vuY ↔ a ≠ .nonPlace) ∧
    (lexical "samudra".toList a r e = some .vuY ↔ r = .ship ∨ r = .human) := by
  simp [lexical]
  cases r <;> decide

-- coverage: 4.2.128 | nagaraSense | Common-noun nagara depends on censure or expertise in the derivative sense.
theorem nagaraSense (a : Area) (r : Referent) (e : Evaluation) :
    lexical "nagara".toList a r e = some .vuY ↔ e = .censure ∨ e = .expertise := by
  simp [lexical]
  cases e <;> decide

-- coverage: 4.2.129 | aranyaHuman | Araṇya selects vuñ for a human referent in the sūtra-only domain.
theorem aranyaHuman (a : Area) (r : Referent) (e : Evaluation) :
    lexical "araRya".toList a r e = some .vuY ↔ r = .human := by
  simp [lexical]

/-!
## Exceptions to district vuñ, 4.2.130–132

In the Kuru case restrict the sense to one outside the human and
human-related cases of 4.2.134. In that domain the Kāśikā gives the
alternatives vuñ and aṇ. We retain them without adjudicating the role
of Kacchādi membership. Rule 132 can also displace ṭhañ on final u.
-/

def country (w : Stem) (a : Area) (k : Territory) (n : NumberUse) : List Affix :=
  let prior := district w a k n
  if a ≠ .nonPlace ∧ upadha w = some 'k' then [.aN]
  else if .vuY ∈ prior then
    if w ∈ ["kuru".toList, "yuganDara".toList] then [.vuY, .aN]
    else if w ∈ ["madra".toList, "vfji".toList] then [.kan]
    else prior
  else prior

-- coverage: 4.2.130 | optionalCountries | Kuru and Yugandhara relax lexical-plural vuñ to vuñ or aṇ outside the later human restriction.
theorem optionalCountries (w : Stem) (a : Area)
    (ha : a ≠ .nonPlace) (hw : w = "kuru".toList ∨ w = "yuganDara".toList) :
    district w a .country .lexicalPlural = [.vuY] ∧
    country w a .country .lexicalPlural = [.vuY, .aN] := by
  rcases hw with rfl | rfl <;> cases a <;> first | contradiction | decide

-- coverage: 4.2.131 | kanCountries | Madra and Vṛji replace the regular lexical-plural district vuñ with kan.
theorem kanCountries (w : Stem) (a : Area)
    (ha : a ≠ .nonPlace) (hw : w = "madra".toList ∨ w = "vfji".toList) :
    district w a .country .lexicalPlural = [.vuY] ∧
    country w a .country .lexicalPlural = [.kan] := by
  rcases hw with rfl | rfl <;> cases a <;> first | contradiction | decide

-- coverage: 4.2.132 | kOverrides | Penultimate k in a place name overrides district vuñ and the u-final provision.
theorem kOverrides (p : Stem) (z : Char) (a : Area) (k : Territory) (n : NumberUse)
    (ha : a ≠ .nonPlace) :
    country (p ++ ['k', z]) a k n = [.aN] := by
  simp [country, ha, penultimate]

theorem iksvakuContrast :
    uForm "ikzvAku".toList .otherPlace = [.ThaY] ∧
    district "ikzvAku".toList .otherPlace .country .lexicalPlural = [.vuY] ∧
    country "ikzvAku".toList .otherPlace .country .lexicalPlural = [.aN] ∧
    country "kaliNga".toList .otherPlace .country .lexicalPlural = [.vuY] := by decide

end Panini.Batch.B078
