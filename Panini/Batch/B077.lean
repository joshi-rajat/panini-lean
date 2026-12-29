import Std

/-!
# Śaiṣika suffixes, Aṣṭādhyāyī 4.2.93–112

Inputs are already in the residual domain of 4.2.92, for instance a suitable
"born there" or "found there" relation. Each function has a separate domain
(lexical examples, adverbs, compounds, village names, or prior derivatives).
The caller supplies lexical and semantic analyses. No unrestricted precedence
between domains, gaṇa completeness, or parsing of continuous text is claimed.

References by sūtra number:
* Kāśikāvṛtti, 4.2.92–114, especially the gaṇa entries, the cow/blanket
  contrast at 100, the restriction at 104, and the exception at 110.
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
* Siddhāntakaumudī, śaiṣikaprakaraṇa, 1313–1333, with Bālamanoramā,
  for the derivations and the distinction between prior gotra and place iñ.
  https://www.premabase.com/siddhanta-kaumudi/p29/index.html
* Sūtra text, pinned ashtadhyayi-com data, entries 1521–1540 (one-based).
  https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt

Spellings are SLP1. Results are uninflected, unaccented stems. Separate
affix identities are retained even where the segmental output agrees.
-/

namespace Panini.Batch.B077

/-- In constructor names Y is ñ, N is ṇ, nya is ña, dh is ḍh,
th is ṭh, and sphak denotes ṣphak. -/
inductive Affix where
  | gha | kha | ya | khaY | dhakaY | dhak | tyak | sphak | aN | yat
  | thak | vuk | tyap | aY | nya | vuY | cha | yaY | iY
  deriving DecidableEq, Repr

def isVowel (c : Char) : Bool := "aAiIuUfFxXeEoO".toList.contains c

/-- First-vowel vṛddhi for the a/i/u/e/o series in the examples. -/
def strengthen : List Char → List Char
  | [] => []
  | c :: cs =>
    if "aA".toList.contains c then 'A' :: cs
    else if "iIeE".toList.contains c then 'E' :: cs
    else if "uUoO".toList.contains c then 'O' :: cs
    else if isVowel c then c :: cs
    else c :: strengthen cs

/-- Junctions used below only. Delete final a/ā/i/ī, or change u to
av before the vowel-initial suffixes in the Raṅku examples. -/
def joinBase (cs : List Char) : String :=
  match cs.reverse with
  | [] => ""
  | c :: rest =>
    if "aAiI".toList.contains c then String.mk rest.reverse
    else if c == 'u' then String.mk rest.reverse ++ "av"
    else String.mk cs

/-- Direction stems in their weak forms for yat, taking the Kāśikā
input forms prāc, apāc, udac, pratyac. No temporal indeclinables. -/
def beforeYat (s : String) : String :=
  if s == "udac" then "udIc"
  else if s == "pratyac" then "pratIc"
  else s

/-- Restricted realizations of the affixes. The r test is confined to
the attested kha, khañ and ṣphak bases below, with no blocking segment.
The consonant-initial tya endings preserve a final ā. -/
def attach (s : String) (a : Affix) : String :=
  let raw := s.toList
  let strong := strengthen raw
  let n := if raw.contains 'r' then "R" else "n"
  match a with
  | .gha => joinBase raw ++ "iya"
  | .kha => joinBase raw ++ "I" ++ n ++ "a"
  | .ya => joinBase raw ++ "ya"
  | .khaY => joinBase strong ++ "I" ++ n ++ "a"
  | .dhakaY => joinBase strong ++ "eyaka"
  | .dhak => joinBase strong ++ "eya"
  | .tyak => String.mk strong ++ "tya"
  | .sphak => joinBase strong ++ "Aya" ++ n ++ "a"
  | .aN | .aY | .nya => joinBase strong ++ "a"
  | .yat => beforeYat s ++ "ya"
  | .thak => joinBase strong ++ "ika"
  | .vuk | .vuY => joinBase strong ++ "aka"
  | .tyap => s ++ "tya"
  | .cha => joinBase raw ++ "Iya"
  | .yaY => joinBase strong ++ "ya"
  | .iY => joinBase strong ++ "i"

/-! ## 4.2.93–103. Lexical choices and denotation -/

inductive Referent where
  | dog | sword | ornament | cow | person | blanket | honey
  deriving DecidableEq, Repr

inductive Region where
  | varnu | elsewhere
  deriving DecidableEq, Repr

/-- Selected members only. Grāma is also independently subject to 94. -/
def katryadi : List String := ["katri", "umBi", "nagara", "grAma"]

def nadyadi : List String := ["nadI", "mahI", "vArARasI"]

def paired : List (String × Referent) :=
  [("kula", .dog), ("kukzi", .sword), ("grIvA", .ornament)]

/-- The 93–95 alternatives accumulate. The 96 denotations are paired,
not a free Cartesian product. At 100 the options occur for nonhuman
animals. The human and blanket controls use 134 and 133 respectively.
An empty list records no analysis in this fragment. -/
def lexical (s : String) (r : Referent) (region : Region) : List Affix :=
  if s == "rAzwra" then [.gha]
  else if s == "avArapAra" then [.kha]
  else if katryadi.contains s then
    (if s == "grAma" then [.ya, .khaY] else []) ++ [.dhakaY]
  else if (paired.map Prod.fst).contains s then
    if paired.contains (s, r) then [.dhakaY] else [.aN]
  else if nadyadi.contains s then [.dhak]
  else if ["dakziRA", "paScAt", "puras"].contains s then [.tyak]
  else if s == "kApiSI" then [.sphak]
  else if s == "raNku" then
    match r with
    | .dog | .cow => [.aN, .sphak]
    | .person => [.vuY]
    | _ => [.aN]
  else if ["div", "prAc", "apAc", "udac", "pratyac"].contains s then [.yat]
  else if s == "kanTA" then
    if region == .varnu then [.vuk] else [.thak]
  else []

def forms (s : String) (r : Referent) (g : Region := .elsewhere) : List String :=
  (lexical s r g).map (attach s)

-- coverage: 4.2.93 | banksAndRealm | Pair rāṣṭra and avārapāra with gha and kha and compute the two stems
theorem banksAndRealm :
    forms "rAzwra" .person = ["rAzwriya"] ∧
    forms "avArapAra" .person = ["avArapArIRa"] := by decide

-- coverage: 4.2.94 | villageChoices | Both grāma formations alongside the 4.2.95 alternative
theorem villageChoices :
    forms "grAma" .person = ["grAmya", "grAmIRa", "grAmeyaka"] := by decide

-- coverage: 4.2.95 | katriStems | First-vowel strengthening and ḍhakañ on katri and umbhi
theorem katriStems :
    forms "katri" .person = ["kAtreyaka"] ∧
    forms "umBi" .person = ["OmBeyaka"] := by decide

-- coverage: 4.2.96 | threePairings | Denotation-sensitive ḍhakañ versus aṇ for all three lexical bases
theorem threePairings (r : Referent) :
    forms "kula" r = (if r = .dog then ["kOleyaka"] else ["kOla"]) ∧
    forms "kukzi" r = (if r = .sword then ["kOkzeyaka"] else ["kOkza"]) ∧
    forms "grIvA" r = (if r = .ornament then ["grEveyaka"] else ["grEva"]) := by
  cases r <;> decide

-- coverage: 4.2.97 | nadiStems | Three nadyādi examples take ḍhak with loss of final ī
theorem nadiStems :
    nadyadi.map (fun s => forms s .person) =
      [["nAdeya"], ["mAheya"], ["vArARaseya"]] := by decide

-- coverage: 4.2.98 | tyakDirections | All three indeclinables with graded first vowel and retained stem ending
theorem tyakDirections :
    forms "dakziRA" .person = ["dAkziRAtya"] ∧
    forms "paScAt" .person = ["pAScAttya"] ∧
    forms "puras" .person = ["pOrastya"] := by decide

-- coverage: 4.2.99 | kapishiHoney | Kāpiśī plus ṣphak in the honey example before inflection
theorem kapishiHoney :
    forms "kApiSI" .honey = ["kApiSAyana"] := by decide

-- coverage: 4.2.100 | rankuContrast | Cow admits both derivatives while a person and a blanket exclude ṣphak
theorem rankuContrast :
    forms "raNku" .cow = ["rANkava", "rANkavAyaRa"] ∧
    forms "raNku" .person = ["rANkavaka"] ∧
    forms "raNku" .blanket = ["rANkava"] := by decide

-- coverage: 4.2.101 | nonTemporalYat | Yat on div and four spatial stems with two weak-stem adjustments
theorem nonTemporalYat :
    ["div", "prAc", "apAc", "udac", "pratyac"].map (fun s => forms s .person) =
      [["divya"], ["prAcya"], ["apAcya"], ["udIcya"], ["pratIcya"]] := by decide

-- coverage: 4.2.102 | kanthaOrdinary | Ṭhak yields kānthika only outside the Varṇu exception
theorem kanthaOrdinary (g : Region) :
    forms "kanTA" .blanket g = ["kAnTika"] ↔ g = .elsewhere := by
  cases g <;> decide

-- coverage: 4.2.103 | kanthaException | Vuk replaces ṭhak at Varṇu and produces kānthaka
theorem kanthaException (r : Referent) :
    lexical "kanTA" r .varnu = [.vuk] ∧ forms "kanTA" r .varnu = ["kAnTaka"] := by
  cases r <;> decide

/-! ## 4.2.104–105. Indeclinables

Use the Kāśikā's restricted list under 104. Only the simple items and
the tasi / tra branches are included. For 105, retain the shared -tana
alternative from 4.3.23 but leave the extra śvas option of 4.3.15 out.
-/

inductive Adverb where
  | simple (text : String)
  | tasi (base : String)
  | tra (base : String)

def Adverb.text : Adverb → String
  | .simple s => s
  | .tasi s => s ++ "tas"
  | .tra s => s ++ "tra"

def adverbForms (a : Adverb) : List String :=
  let t := attach a.text .tyap
  match a with
  | .tasi _ | .tra _ => [t]
  | .simple s =>
    if ["amA", "iha", "kva"].contains s then [t]
    else if ["Ezamas", "hyas", "Svas"].contains s then [t, s ++ "tana"]
    else []

-- coverage: 4.2.104 | adverbAttachment | Tyap preserves the adverb after tasi and tra and applies to listed simple items
theorem adverbAttachment (s : String) :
    adverbForms (.tasi s) = [s ++ "tas" ++ "tya"] ∧
    adverbForms (.tra s) = [s ++ "tra" ++ "tya"] ∧
    adverbForms (.simple "iha") = ["ihatya"] ∧
    adverbForms (.simple "kva") = ["kvatya"] ∧
    adverbForms (.simple "amA") = ["amAtya"] ∧
    adverbForms (.simple "uparizwAt") = [] := by
  exact ⟨rfl, rfl, by decide⟩

-- coverage: 4.2.105 | temporalOptions | Optional tyap alongside the tana realization on all three time adverbs
theorem temporalOptions :
    adverbForms (.simple "Ezamas") = ["Ezamastya", "Ezamastana"] ∧
    adverbForms (.simple "hyas") = ["hyastya", "hyastana"] ∧
    adverbForms (.simple "Svas") = ["Svastya", "Svastana"] := by decide

/-! ## 4.2.106–108. Compound structure

Use the tīra / rūpya reading of the Kāśikā. Distinguish a genuine
uttarapada from a stem preceded by the affix bahuc. The three directions
are those of the commentary's hall examples. The selected compounds have
no overlap between the tīra/rūpya and direction branches. A proper-name
control tests affix choice only, since the location of vṛddhi can differ.
-/

inductive Structure where
  | simple (s : String)
  | bahuc (s : String)
  | compound (first last : String)
  deriving Repr

def Structure.text : Structure → String
  | .simple s => s
  | .bahuc s => "bahu" ++ s
  | .compound x y => x ++ y

def direction (s : String) : Bool :=
  ["pUrva", "dakziRa", "apara"].contains s

/-- The default aṇ here is local to this comparison with 106–108. -/
def memberAffix (w : Structure) (isName : Bool) : Affix :=
  match w with
  | .compound x y =>
    if y == "tIra" then .aY
    else if y == "rUpya" then .nya
    else if direction x then
      if y == "madra" then .aY else if isName then .aN else .nya
    else .aN
  | _ => .aN

def memberStem (w : Structure) (isName : Bool) : String :=
  attach w.text (memberAffix w isName)

-- coverage: 4.2.106 | lastMemberTest | Compound tīra and rūpya choose añ and ña respectively while prefixed bahuc does not
theorem lastMemberTest (x : String) (named : Bool) :
    memberAffix (.compound x "tIra") named = .aY ∧
    memberAffix (.compound x "rUpya") named = .nya ∧
    memberAffix (.bahuc "tIra") named = .aN ∧
    memberStem (.compound "palvala" "tIra") false = "pAlvalatIra" ∧
    memberStem (.compound "Siva" "rUpya") false = "SEvarUpya" := by
  exact ⟨rfl, rfl, rfl, by decide⟩

-- coverage: 4.2.107 | hallCondition | A directional first member licenses ña for a hall exactly outside proper-name use
theorem hallCondition (x : String) (named : Bool) :
    memberAffix (.compound x "SAlA") named = .nya ↔
      direction x = true ∧ named = false := by
  cases h : direction x <;> cases named <;> simp [memberAffix, h]

theorem easternHall :
    memberStem (.compound "pUrva" "SAlA") false = "pOrvaSAla" ∧
    memberAffix (.compound "pUrva" "izukAmaSamI") true = .aN := by decide

-- coverage: 4.2.108 | madraCondition | Madra requires the inherited direction and takes añ even in name use
theorem madraCondition (x : String) (named : Bool) :
    memberAffix (.compound x "madra") named = .aY ↔ direction x = true := by
  cases h : direction x <;> simp [memberAffix, h]

theorem easternAndWesternMadra :
    memberStem (.compound "pUrva" "madra") true = "pOrvamadra" ∧
    memberStem (.compound "apara" "madra") true = "Aparamadra" := by decide

/-! ## 4.2.109–110. Northern villages

Count phonological vowels, with each diphthong one SLP1 symbol. The input
accent is a one-based vowel number. Only the contrast with ordinary aṇ
is modeled, ignoring other geographic suffixes. The paladyādi sample is
restricted to two members. The three exclusions are independently tested.
-/

def vowelCount (w : Structure) : Nat := (w.text.toList.filter isVowel).length

def penultimateK (w : Structure) : Bool :=
  match w.text.toList.reverse with
  | _ :: c :: _ => c == 'k'
  | _ => false

def prasthaCompound : Structure → Bool
  | .compound _ last => last == "prasTa"
  | _ => false

def exception110 (w : Structure) : Bool :=
  prasthaCompound w || ["paladI", "parizad"].contains w.text || penultimateK w

def villageAffix (w : Structure) (north : Bool) (accent : Nat) : Affix :=
  if exception110 w then .aN
  else if north && 2 < vowelCount w && accent == vowelCount w then .aY
  else .aN

-- coverage: 4.2.109 | villageCriterion | Northern final accent and at least three vowels are jointly necessary and sufficient outside 110
theorem villageCriterion (w : Structure) (north : Bool) (accent : Nat) :
    villageAffix w north accent = .aY ↔
    exception110 w = false ∧ north = true ∧ 2 < vowelCount w ∧ accent = vowelCount w := by
  cases e : exception110 w <;> simp [villageAffix, e, and_assoc]

theorem villageTests :
    let s := Structure.compound "Siva" "pura"
    villageAffix s true 4 = .aY ∧ attach s.text (villageAffix s true 4) = "SEvapura" ∧
    villageAffix s true 3 = .aN ∧ villageAffix s false 4 = .aN ∧
    villageAffix (.simple "DvajI") true 2 = .aN := by decide

-- coverage: 4.2.110 | overridesNorthernVillage | Prastha compound or sampled paladyādi or penultimate k forces aṇ despite 109
theorem overridesNorthernVillage (w : Structure) (north : Bool) (accent : Nat)
    (h : (∃ x, w = .compound x "prasTa") ∨ w.text = "paladI" ∨
          w.text = "parizad" ∨ penultimateK w = true) :
    villageAffix w north accent = .aN := by
  have exc : exception110 w = true := by
    rcases h with ⟨x, rfl⟩ | hp | hp | hk
    · simp [exception110, prasthaCompound]
    · simp [exception110, hp]
    · simp [exception110, hp]
    · simp [exception110, hk]
  simp [villageAffix, exc]

theorem threeVetoes :
    let p := Structure.compound "mAdrI" "prasTa"
    let l := Structure.simple "paladI"
    let k := Structure.simple "nilInaka"
    vowelCount p = 4 ∧ vowelCount l = 3 ∧ vowelCount k = 4 ∧
    villageAffix p true 4 = .aN ∧ villageAffix l true 3 = .aN ∧
    villageAffix k true 4 = .aN ∧
    attach l.text (villageAffix l true 3) = "pAlada" ∧
    attach k.text (villageAffix k true 4) = "nElInaka" ∧
    penultimateK (.simple "Sivapura") = false := by decide

/-! ## 4.2.111–112. History of an already derived base

The technical gotra condition is on the *prior suffix*. Here the new
relation is held fixed as śaiṣika. Compare against cha of 4.2.114 on
vṛddha bases. For yañ only the Kaṇva example of kaṇvādi is selected.
The iñ examples exclude the eastern/Bharata disyllables of 4.2.113.
The prior affix and its purpose are supplied, its stem is computed.
-/

inductive Earlier where
  | yan | inAffix
  deriving DecidableEq, Repr

inductive Purpose where
  | gotra | place
  deriving DecidableEq, Repr

structure History where
  base : String
  prior : Earlier
  purpose : Purpose
  deriving Repr

def priorStem (h : History) : String :=
  attach h.base (match h.prior with | .yan => .yaY | .inAffix => .iY)

def secondary (h : History) : Affix :=
  if h.purpose == .gotra then
    match h.prior with
    | .yan => if h.base == "kaRva" then .aN else .cha
    | .inAffix => .aN
  else .cha

/-- In the Kaṇva + yañ example delete the prior -ya before aṇ,
combining the vowel loss and the y loss of 6.4.151. -/
def secondaryStem (h : History) : String :=
  let intermediate := priorStem h
  let a := secondary h
  let input :=
    if h.prior == .yan && a == .aN then
      String.mk ((intermediate.toList.reverse.drop 2).reverse)
    else intermediate
  attach input a

-- coverage: 4.2.111 | kanvaDerivation | From Kaṇva with gotra yañ derive kāṇvya and then kāṇva by aṇ with y loss
theorem kanvaDerivation :
    let h : History := ⟨"kaRva", .yan, .gotra⟩
    priorStem h = "kARvya" ∧ secondary h = .aN ∧ secondaryStem h = "kARva" := by
  decide

/-- Changing the purpose leaves the prior spelling alone. -/
theorem priorSpelling (s : String) (a : Earlier) (p q : Purpose) :
    priorStem ⟨s, a, p⟩ = priorStem ⟨s, a, q⟩ := rfl

-- coverage: 4.2.112 | inAffixHistory | On the selected iñ domain aṇ depends on the prior technical gotra use
theorem inAffixHistory (s : String) (p : Purpose) :
    secondary ⟨s, .inAffix, p⟩ = .aN ↔ p = .gotra := by
  cases p <;> simp [secondary]

theorem gotraAndPlace :
    let d : History := ⟨"dakza", .inAffix, .gotra⟩
    let s : History := ⟨"sutaNgama", .inAffix, .place⟩
    priorStem d = "dAkzi" ∧ secondaryStem d = "dAkza" ∧
    priorStem s = "sOtaNgami" ∧ secondary s = .cha ∧
    secondaryStem s = "sOtaNgamIya" := by decide

end Panini.Batch.B077
