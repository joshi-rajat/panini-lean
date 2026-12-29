import Std

/-!
# Śaiṣika affixes across the end of 4.2 and the start of 4.3

The input is an analysed, otherwise eligible śaiṣika derivation. The
functions below compute local contributions to affix selection and two
base replacements. An empty list or `none` leaves the query to other
rules. The functions do not implement the whole system of competitors,
accent, realization of the affixes, or inflection. Strings use SLP1, so
each sound, including an aspirate or diphthong, occupies one character.

Readings and controls follow the Kāśikāvṛtti on
[4.2.133–145](https://sa.wikisource.org/wiki/काशिका/चतुर्थोऽध्यायः/द्वितीयः_पादः)
and [4.3.1–7](https://sa.wikisource.org/wiki/काशिका/चतुर्थोऽध्यायः/तृतीयः_पादः).
For the phonological test of vṛddha see
[1.1.1 and 1.1.73](https://sa.wikisource.org/wiki/काशिका/प्रथमोऽध्यायः/प्रथमः_पादः).
Numbering follows the
[pinned text](https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt).
-/

namespace Panini.Batch.B079

/-- Keep aṇ and añ distinct even though later operations can obscure the distinction. -/
inductive Affix where
  | aN | vuY | Ca | KaY | yat | WaY | aY
  deriving DecidableEq, Repr

open Affix

/-- The denotation of the derivative, distinct from the base's meaning.
The ordinary person is someone other than a foot soldier. Laughter and
speech are taken as attributes of the person. -/
inductive Referent where
  | person | infantry | laughter | speech | cow | gruel | fruit | water
  deriving DecidableEq, Repr

def Referent.human : Referent → Bool
  | .person | .infantry => true
  | _ => false

def Referent.inPerson : Referent → Bool
  | .laughter | .speech => true
  | _ => false

/-! ## Kacchādi and the Sālva restriction -/

/-- A four-entry sample. The geographical interpretation must also hold. -/
def kacchadi := ["kacCa", "sinDu", "varRu", "sAlva"]

def fromCountry (name : String) (place : Bool) (r : Referent) : Option Affix :=
  if place = true ∧ name ∈ kacchadi then
    let usual := if r.human || r.inPerson then vuY else aN
    if name = "sAlva" then
      match r with
      | .infantry => some aN
      | .cow | .gruel => some vuY
      | _ => some usual
    else some usual
  else none

-- coverage: 4.2.133 | country_default | Four place names receive aṇ on residual readings, with the Sālva exceptions accounted for.
theorem country_default (name : String) (place : Bool) (r : Referent) :
    fromCountry name place r = some aN ↔
      place = true ∧ name ∈ kacchadi ∧
      (r = .fruit ∨ r = .water ∨ (name = "sAlva" ∧ r = .infantry) ∨
        (name ≠ "sAlva" ∧ (r = .cow ∨ r = .gruel))) := by
  by_cases h : place = true ∧ name ∈ kacchadi
  · rw [fromCountry, if_pos h]
    simp only [h.1, h.2, true_and]
    by_cases hs : name = "sAlva" <;> cases r <;> simp [hs, Referent.human, Referent.inPerson]
  · rw [fromCountry, if_neg h]
    exact ⟨by intro he; contradiction, fun ⟨hp, hn, _⟩ => (h ⟨hp, hn⟩).elim⟩

-- coverage: 4.2.134 | human_vun | For the three ordinary sampled countries, vuñ covers humans and their laughter or speech.
theorem human_vun {name : String} (listed : name ∈ kacchadi) (hs : name ≠ "sAlva")
    (r : Referent) :
    fromCountry name true r = some vuY ↔
      r = .person ∨ r = .infantry ∨ r = .laughter ∨ r = .speech := by
  rw [fromCountry, if_pos ⟨rfl, listed⟩]
  cases r <;> simp [hs, Referent.human, Referent.inPerson]

-- coverage: 4.2.135 | infantry_boundary | Only Sālva among these place names excludes the foot soldier from human vuñ.
theorem infantry_boundary {name : String} (listed : name ∈ kacchadi) :
    fromCountry name true .infantry = (if name = "sAlva" then some aN else some vuY) ∧
    fromCountry name true .person = some vuY ∧
    fromCountry name true .laughter = some vuY ∧
    fromCountry name true .speech = some vuY := by
  simp only [fromCountry, listed, true_and, ↓reduceIte]
  by_cases hs : name = "sAlva" <;> simp [hs, Referent.human, Referent.inPerson]

-- coverage: 4.2.136 | cattle_and_gruel | The cow and gruel have the opposite geographical distribution from the infantryman.
theorem cattle_and_gruel {name : String} (listed : name ∈ kacchadi) :
    fromCountry name true .cow = fromCountry name true .gruel ∧
    (fromCountry name true .cow = some vuY ↔ name = "sAlva") := by
  simp only [fromCountry, listed, true_and, ↓reduceIte]
  by_cases hs : name = "sAlva" <;> simp [hs, Referent.human, Referent.inPerson]

theorem geographical_controls :
    fromCountry "sinDu" false .person = none ∧
    fromCountry "sAlva" false .cow = none ∧
    fromCountry "parvata" true .cow = none := by decide

/-! ## Local cha proposals

We separate the meaning of the base from that of the derivative. A
compound has two supplied members. We take their surface concatenation
without further sandhi. The bahuc construction is distinguished from
an actual compound. A geographical reading and its region are supplied.
The Bhāradvāja requirement concerns a place, even if a lineage with
that name is available. We only return the cha proposals of 4.2.137–145
and the alternative aṇ of 4.2.144.
-/

inductive Geography where
  | nonPlace | eastern | bharadvaja | elsewhere
  deriving DecidableEq, Repr

inductive Base where
  | simple (word : String)
  | compound (first last : String)
  | bahuc (word : String)
  deriving DecidableEq, Repr

def Base.sounds : Base → List Char
  | .simple w => w.toList
  | .compound f l => f.toList ++ l.toList
  | .bahuc w => "bahu".toList ++ w.toList

/-- Phonological vṛddha only. Alternative designations of names,
eastern e/o stems and pronouns are outside this feature test. -/
def isVowel (x : Char) := "aAiIuUfFxXeEoO".toList.contains x

def vrddha (xs : List Char) : Bool :=
  match xs.find? isVowel with
  | some v => ['A', 'E', 'O'].contains v
  | none => false

/-- Check aka, ika and penultimate kh. We omit the supplementary
extension for other stems with penultimate k. -/
def ending141 (xs : List Char) : Bool :=
  match xs.reverse with
  | 'a' :: 'k' :: 'a' :: _ | 'a' :: 'k' :: 'i' :: _ | _ :: 'K' :: _ => true
  | _ => false

/-- Four unproblematic entries without further special operations. -/
def gahadi := ["gaha", "antaHsTa", "sama", "vizama"]

/-- The first four finals in 4.2.142, leaving aside the last member
written hṛda in the pinned Devanāgarī and hrada in the Kāśikā. -/
def finals142 := ["kanTA", "palada", "nagara", "grAma"]

def geographicallyLicensed (g : Geography) (b : Base) : Bool :=
  let byMember := match b with
    | .compound f l =>
      l == "garta" || (g == .eastern && f == "kawa") ||
        (vrddha b.sounds && finals142.contains l)
    | .simple w => g == .bharadvaja && ["kfkaRa", "parRa"].contains w
    | .bahuc _ => false
  g != .nonPlace && (byMember || (vrddha b.sounds && ending141 b.sounds))

def chaLicensed (g : Geography) (b : Base) : Bool :=
  let byLexeme := match b with
    | .simple w => gahadi.contains w || w == "rAjan" || w == "parvata"
    | _ => false
  byLexeme || geographicallyLicensed g b

/-- Replace only the final of simple rājan.
The resulting rājak is the base immediately before cha. -/
def chaStem (b : Base) : String :=
  if b = .simple "rAjan" then String.mk (b.sounds.dropLast ++ ['k'])
  else String.mk b.sounds

abbrev Analysis := String × Affix

def chaOffers (g : Geography) (b : Base) (r : Referent) : List Analysis :=
  (if chaLicensed g b then [(chaStem b, Ca)] else []) ++
  (if b = .simple "parvata" ∧ r.human = false then [("parvata", aN)] else [])

private theorem has_cha {g : Geography} {b : Base} (h : chaLicensed g b = true)
    (r : Referent) : (chaStem b, Ca) ∈ chaOffers g b r := by
  simp [chaOffers, h]

-- coverage: 4.2.137 | garta_member | Cha for geographical compounds with final garta, excluding the bahuc analysis.
theorem garta_member (g : Geography) (hg : g ≠ .nonPlace) (f : String) (r : Referent) :
    chaOffers g (.compound f "garta") r = [(f ++ "garta", Ca)] ∧
    chaOffers g (.bahuc "garta") r = [] := by
  constructor
  · simp [chaOffers, chaStem, chaLicensed, geographicallyLicensed, hg, Base.sounds]
    <;> rfl
  · cases g <;> rfl

-- coverage: 4.2.138 | gaha_sample | Four gahādi entries obtain cha independently of the geographical feature.
theorem gaha_sample {w : String} (h : w ∈ gahadi) (g : Geography) (r : Referent) :
    (chaStem (.simple w), Ca) ∈ chaOffers g (.simple w) r := by
  apply has_cha
  simp [chaLicensed, h]

-- coverage: 4.2.139 | eastern_kata | Eastern two-member place names beginning with kaṭa obtain cha for every final member.
theorem eastern_kata (l : String) (r : Referent) :
    chaOffers .eastern (.compound "kawa" l) r = [("kawa" ++ l, Ca)] ∧
    chaOffers .elsewhere (.compound "kawa" "Goza") r = [] := by
  constructor
  · simp [chaOffers, chaStem, chaLicensed, geographicallyLicensed, Base.sounds]
    <;> rfl
  · rfl

-- coverage: 4.2.140 | final_k | Simple rājan undergoes a final n to k substitution together with cha outside geographical usage.
theorem final_k (r : Referent) :
    chaOffers .nonPlace (.simple "rAjan") r = [("rAjak", Ca)] ∧
    chaOffers .nonPlace (.compound "mahA" "rAjan") r = [] := by
  constructor <;> rfl

private theorem vrddha_append {xs : List Char} (h : vrddha xs = true)
    (ys : List Char) : vrddha (xs ++ ys) = true := by
  unfold vrddha at *
  rw [List.find?_append]
  cases hv : xs.find? isVowel <;> simp [hv] at h ⊢
  exact h

-- coverage: 4.2.141 | shaped_names | Detect aka, ika and kh before the last sound after any phonologically vṛddha prefix of a place name.
theorem shaped_names (g : Geography) (hg : g ≠ .nonPlace)
    (xs : List Char) (h : vrddha xs = true) (last : Char) (r : Referent) :
    ∀ ys ∈ [['a', 'k', 'a'], ['i', 'k', 'a'], ['K', last]],
      let b := Base.simple (String.mk (xs ++ ys))
      (chaStem b, Ca) ∈ chaOffers g b r := by
  intro ys hy
  have he : ending141 (xs ++ ys) = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;> simp [ending141, List.reverse_append]
    <;> cases last <;> rfl
  apply has_cha
  have hv := vrddha_append h ys
  change vrddha (Base.simple (String.mk (xs ++ ys))).sounds = true at hv
  change ending141 (Base.simple (String.mk (xs ++ ys))).sounds = true at he
  simp [chaLicensed, geographicallyLicensed, hg, hv, he]

-- coverage: 4.2.142 | vrddha_compound | Propagate phonological vṛddha from the first member to four sampled compound finals.
theorem vrddha_compound (g : Geography) (hg : g ≠ .nonPlace)
    (f l : String) (hf : vrddha f.toList = true) (hl : l ∈ finals142) (r : Referent) :
    chaOffers g (.compound f l) r = [(f ++ l, Ca)] := by
  have hv := vrddha_append hf l.toList
  unfold String.toList at hv
  simp [chaOffers, chaStem, chaLicensed, geographicallyLicensed, hg, Base.sounds, hv, hl]
  <;> rfl

theorem geographical_examples :
    chaOffers .elsewhere (.simple "ArIhaRaka") .water = [("ArIhaRaka", Ca)] ∧
    chaOffers .elsewhere (.simple "ASvapaTika") .water = [("ASvapaTika", Ca)] ∧
    chaOffers .elsewhere (.simple "kOwiSiKa") .water = [("kOwiSiKa", Ca)] ∧
    chaOffers .elsewhere (.compound "dAkzi" "grAma") .water = [("dAkzigrAma", Ca)] ∧
    chaOffers .elsewhere (.compound "dakzi" "grAma") .water = [] ∧
    chaOffers .nonPlace (.compound "dAkzi" "grAma") .water = [] ∧
    chaOffers .elsewhere (.simple "dAkzigrAma") .water = [] := by decide

-- coverage: 4.2.143 | mountain_cha | Cha is available for all parvata referents, and alone for people.
theorem mountain_cha (g : Geography) (r : Referent) :
    ("parvata", Ca) ∈ chaOffers g (.simple "parvata") r ∧
    (chaOffers g (.simple "parvata") r = [("parvata", Ca)] ↔
      r = .person ∨ r = .infantry) := by
  cases r <;> simp [chaOffers, chaLicensed, chaStem, Base.sounds, Referent.human]

-- coverage: 4.2.144 | mountain_option | Parvata allows aṇ alongside cha exactly for nonhuman denotations in the sample.
theorem mountain_option (g : Geography) (r : Referent) :
    chaOffers g (.simple "parvata") r = [("parvata", Ca), ("parvata", aN)] ↔
      r ≠ .person ∧ r ≠ .infantry := by
  cases r <;> simp [chaOffers, chaLicensed, chaStem, Base.sounds, Referent.human]

-- coverage: 4.2.145 | regional_reading | Kṛkaṇa and parṇa require Bhāradvāja as a geographical qualifier of the base for this cha.
theorem regional_reading (g : Geography) (r : Referent) :
    (chaOffers g (.simple "kfkaRa") r = [("kfkaRa", Ca)] ↔ g = .bharadvaja) ∧
    (chaOffers g (.simple "parRa") r = [("parRa", Ca)] ↔ g = .bharadvaja) := by
  cases g <;> cases r <;> decide

/-! ## Yuṣmad and asmad

The geographical condition has ended. We compare singular reference
and ordinary plural reference, leaving aside duals. These are outputs
before strengthening, affix realization or separate operations on the
pronouns. In particular, the singular cha branch still shows the input
pronoun here. The forms tvadīya and madīya need further operations.
-/

inductive Number where
  | singular | plural
  deriving DecidableEq, Repr

def pronounStem (w : String) (n : Number) (a : Affix) : String :=
  if a = KaY ∨ a = aN then
    if w = "yuzmad" then
      if n = .singular then "tavaka" else "yuzmAka"
    else if w = "asmad" then
      if n = .singular then "mamaka" else "asmAka"
    else w
  else w

def pronounOffers (w : String) (n : Number) : List Analysis :=
  if w ∈ ["yuzmad", "asmad"] then
    [KaY, Ca, aN].map fun a => (pronounStem w n a, a)
  else []

-- coverage: 4.3.1 | pronoun_options | Both pronouns individually license all three affixes at both represented numbers.
theorem pronoun_options (w : String) (n : Number) (a : Affix) :
    (∃ s, (s, a) ∈ pronounOffers w n) ↔
      (w = "yuzmad" ∨ w = "asmad") ∧ (a = KaY ∨ a = Ca ∨ a = aN) := by
  have proj : (∃ s, (s, a) ∈ pronounOffers w n) ↔
      a ∈ (pronounOffers w n).map Prod.snd := by
    rw [List.mem_map]
    constructor
    · rintro ⟨s, hs⟩
      exact ⟨(s, a), hs, rfl⟩
    · rintro ⟨⟨s, t⟩, hs, ht⟩
      change t = a at ht
      subst t
      exact ⟨s, hs⟩
  rw [proj]
  unfold pronounOffers
  split <;> simp_all

-- coverage: 4.3.2 | plural_pairing | Ordered yuṣmāka and asmāka substitutions under each of khañ and aṇ in the plural.
theorem plural_pairing (a : Affix) :
    (("yuzmAka", a) ∈ pronounOffers "yuzmad" .plural ↔ a = KaY ∨ a = aN) ∧
    (("asmAka", a) ∈ pronounOffers "asmad" .plural ↔ a = KaY ∨ a = aN) ∧
    ("yuzmAka", a) ∉ pronounOffers "asmad" .plural ∧
    ("asmAka", a) ∉ pronounOffers "yuzmad" .plural := by
  cases a <;> decide

-- coverage: 4.3.3 | singular_pairing | Singular tavaka and mamaka replace the plural stems under the same two affixes.
theorem singular_pairing (a : Affix) :
    (("tavaka", a) ∈ pronounOffers "yuzmad" .singular ↔ a = KaY ∨ a = aN) ∧
    (("mamaka", a) ∈ pronounOffers "asmad" .singular ↔ a = KaY ∨ a = aN) ∧
    ("yuzmAka", a) ∉ pronounOffers "yuzmad" .singular ∧
    ("asmAka", a) ∉ pronounOffers "asmad" .singular := by
  cases a <;> decide

theorem cha_keeps_pronoun (n : Number) (s : String) :
    ((s, Ca) ∈ pronounOffers "yuzmad" n ↔ s = "yuzmad") ∧
    ((s, Ca) ∈ pronounOffers "asmad" n ↔ s = "asmad") := by
  simp [pronounOffers, pronounStem]

/-! ## Ardha, compounds and geographical subdivisions

For a compound, direction is a property of the first member in its
actual use. The whole stem designates the part in 4.3.7. As in the
Kāśikā at 4.3.5, para and avara in directional use still select yat
in ordinary contexts. The intersection of this special group with
directional geographical subdivisions is left open. The separate
vārttika on other compounds at 4.3.4 is outside this classifier.
-/

inductive Division where
  | ordinary | villagePart | districtPart
  deriving DecidableEq, Repr

def specialFirst := ["para", "avara", "aDama", "uttama"]

def halfOffers (b : Base) (direction : Bool) (d : Division) : List Affix :=
  match b with
  | .simple w => if w = "arDa" then [yat] else []
  | .compound f l =>
    if l ≠ "arDa" then []
    else if f ∈ specialFirst then
      if direction ∧ d ≠ .ordinary then [] else [yat]
    else if direction then
      let ordinary := [yat, WaY]
      if d = .ordinary then ordinary
      else ordinary.map fun a => if a = yat then aY else a
    else []
  | .bahuc _ => []

-- coverage: 4.3.4 | bare_half | Yat is selected for bare ardha only among the simple stems queried here.
theorem bare_half (w : String) (d : Division) :
    halfOffers (.simple w) false d = [yat] ↔ w = "arDa" := by
  by_cases h : w = "arDa" <;> simp [halfOffers, h]

-- coverage: 4.3.5 | four_first | Four first members give only yat in ordinary contexts, including directional para and avara.
theorem four_first (f : String) (direction : Bool) :
    halfOffers (.compound f "arDa") direction .ordinary = [yat] ↔
      f = "para" ∨ f = "avara" ∨ f = "aDama" ∨ f = "uttama" := by
  by_cases h : f ∈ specialFirst <;> cases direction <;>
    simp [halfOffers, h] <;> simpa [specialFirst] using h

-- coverage: 4.3.6 | directions | A directional first member outside the four exceptions gives both yat and ṭhañ in ordinary contexts.
theorem directions (f l : String) (direction : Bool) :
    halfOffers (.compound f l) direction .ordinary = [yat, WaY] ↔
      l = "arDa" ∧ direction = true ∧ f ∉ specialFirst := by
  by_cases last : l = "arDa" <;> by_cases h : f ∈ specialFirst <;>
    cases direction <;> simp [halfOffers, h, last]

-- coverage: 4.3.7 | subdivisions | For the nonspecial directional compounds, village or district parts replace yat by añ while retaining ṭhañ.
theorem subdivisions (f : String) (h : f ∉ specialFirst) (d : Division) :
    let forms := halfOffers (.compound f "arDa") true d
    WaY ∈ forms ∧ (aY ∈ forms ↔ d = .villagePart ∨ d = .districtPart) ∧
    (yat ∈ forms ↔ d = .ordinary) ∧ aN ∉ forms := by
  cases d <;> simp [halfOffers, h]

theorem directional_controls :
    halfOffers (.compound "para" "arDa") true .ordinary = [yat] ∧
    halfOffers (.compound "avara" "arDa") false .ordinary = [yat] ∧
    halfOffers (.compound "pUrva" "arDa") true .ordinary = [yat, WaY] ∧
    halfOffers (.compound "pUrva" "arDa") true .villagePart = [aY, WaY] ∧
    halfOffers (.compound "dakziRa" "arDa") true .districtPart = [aY, WaY] ∧
    halfOffers (.compound "pUrva" "grAma") true .villagePart = [] ∧
    halfOffers (.compound "gOtama" "arDa") false .villagePart = [] := by decide

end Panini.Batch.B079
