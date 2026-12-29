import Std

/-!
# Ārhīya taddhitas, Aṣṭādhyāyī 5.1.36–55

This fragment takes a parsed stem, the case in the explanatory phrase,
and the intended relation. It computes affix alternatives, preserving
the difference between a retained affix and luk of that affix. The order
of alternatives carries no preference. Empty output means that this
fragment supplies no derivation.

The spellings and affix names use SLP1. In particular aR = अण्, aY = अञ्,
WaY = ठञ्, Wak = ठक्, Wan = ठन्, zWan = ष्ठन्, Ca = छ and Ka = ख.
Inputs are already segmented, with dvigu status supplied. We take only
non-name compounds and a small lexicon of commentary examples. We omit
the subsequent sound changes, accent, feminine formation, inflection and
additional vārttikas. Lexical scope varies by relation.

Sources:
* Sūtra text, https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt
* Bhaṭṭoji, Vaiyākaraṇa-siddhānta-kaumudī, ārhīyaprakaraṇa, §§1701–1721,
  https://www.premabase.com/siddhanta-kaumudi/p34/textbook/index.html
* Kāśikā, https://sanskritvidya.com/panini/5/1/36 and
  https://sanskritvidya.com/panini/5/1/39 and
  https://sanskritvidya.com/panini/5/1/47
* For the alternatives after dvigu see the Kāśikā and Kaumudī at
  https://sanskritvidya.com/panini/5/1/54 and
  https://sanskritvidya.com/panini/5/1/55
-/

namespace Panini.Batch.B097

inductive Affix where
  | aR | aY | yat | Ca | WaY | Wak | Wan | kan | zWan | Ka
  deriving DecidableEq, Repr

inductive Outcome where
  | overt (affix : Affix)
  | luk (affix : Affix)
  deriving DecidableEq, Repr

inductive Count where
  | dvi | tri | catur
  deriving DecidableEq, Repr

inductive Stem where
  | word (s : String)
  | compound (first last : String)
  | dvigu (n : Count) (last : String)
  deriving Repr

inductive Vibhakti where
  | nom | acc | ins | dat | abl | gen | loc
  deriving DecidableEq, Repr

inductive PurchaseRole where
  | price | buyer | implement
  deriving DecidableEq, Repr

inductive Cause where
  | connection | portent | other
  deriving DecidableEq, Repr

inductive SowingRole where
  | seed | sower
  deriving DecidableEq, Repr

inductive Payment where
  | interest | revenue | profit | duty | bribe | other
  deriving DecidableEq, Repr

inductive Transport where
  | takes | carries | brings
  deriving Repr

inductive Use where
  | holds | removes | cooks
  deriving Repr

inductive Relation where
  | purchase (role : PurchaseRole)
  | cause (kind : Cause)
  | lord
  | known
  | field (role : SowingRole)
  | givenIn (kind : Payment)
  | transport (verb : Transport)
  | capacity (verb : Use)
  deriving Repr

/-- The case belongs to the input term. In 5.1.47 the locus is the
meaning of the derivative, while the payment itself is nominative. -/
def governed : Relation → Vibhakti
  | .purchase _ => .ins
  | .cause _ | .lord | .field _ => .gen
  | .known => .loc
  | .givenIn _ => .nom
  | .transport _ | .capacity _ => .acc

def numerals := ["paYcan", "saptan"]
def measures := ["prasTa", "AQaka", "Acita", "pAtra", "kulija"]
def horseGroup := ["aSva", "aSman"]
def ordinals := ["dvitIya", "tftIya"]
def threeMeasures := ["AQaka", "Acita", "pAtra"]

/-- Only used on the sample vocabulary. The two numerals take kan
(5.1.22). The measures here and gopuccha keep ṭhañ (5.1.18–19).
The remaining ordinary words, including bare niṣka, take ṭhak. -/
def inherited (s : String) : Affix :=
  if s ∈ numerals then .kan
  else if s ∈ measures ∨ s = "gopucCa" then .WaY
  else .Wak

/-- 5.1.35–36 with luk of the residual ṭhañ under 5.1.28. -/
def weight (n : Count) (s : String) : List Outcome :=
  if s = "SARa" then
    let options := [Outcome.overt .yat, .luk .WaY]
    if n = .dvi ∨ n = .tri then .overt .aR :: options else options
  else []

def nuclei (s : String) : Nat :=
  (s.toList.filter fun c => "aAiIuUfFxXeEoO".toList.contains c).length

def causeWords :=
  ["go", "Dana", "yaSas", "svarga", "vijaya", "putra"] ++
    numerals ++ measures ++ horseGroup

/-- 5.1.39 tests the number of vowel sounds in the stem before affixation.
The three exclusions preserve the earlier, lexically dependent affix. -/
def causeAffix (s : String) : Affix :=
  if (s = "go" ∨ nuclei s = 2) ∧ s ∉ numerals ∧ s ∉ measures ∧ s ∉ horseGroup
    then .yat
    else inherited s

/-- The assignment in 5.1.41 recurs in two further relations. -/
def earth (s : String) : List Outcome :=
  if s = "sarvaBUmi" then [.overt .aR]
  else if s = "pfTivI" then [.overt .aY]
  else []

def causeChoices (s : String) : List Outcome :=
  if s ∈ causeWords then
    let basic := [Outcome.overt (causeAffix s)]
    if s = "putra" then .overt .Ca :: basic else basic
  else earth s

/-- In this payment context ardha and bhāga each mean half a rūpaka. -/
def paymentChoices (s : String) : List Outcome :=
  if s ∈ ordinals ∨ s = "arDa" then [.overt .Wan]
  else if s = "BAga" then [.overt .yat, .overt .Wan]
  else if s ∈ numerals then [.overt (inherited s)]
  else []

/-- First interpretation of 5.1.50 in the Kaumudī: bhāra is the final
member. The alternative reading with the goods themselves as loads is
outside this model. Two representatives of vaṃśādi are used. -/
def loadChoices (first last : String) : List Outcome :=
  if first ∈ ["vaMSa", "ikzu"] ∧ last = "BAra" then [.overt .Wak] else []

/-- The two optional overt affixes escape the general dvigu luk of 5.1.28.
The remaining ṭhañ is elided, or additionally retained after kulija. -/
def compoundMeasure : List Outcome := [.overt .zWan, .overt .Ka, .luk .WaY]

def quantityChoices : Stem → List Outcome
  | .word s =>
      if s ∈ threeMeasures then [.overt .Ka, .overt (inherited s)]
      else if s = "prasTa" then [.overt (inherited s)] else []
  | .dvigu _ s =>
      if s ∈ threeMeasures then compoundMeasure
      else if s = "kulija" then compoundMeasure ++ [.overt .WaY] else []
  | .compound _ _ => []

def assign : Relation → Stem → List Outcome
  | .purchase .price, .word s =>
      if s ∈ ["prasTa", "gopucCa", "nizka"] then [.overt (inherited s)] else []
  | .purchase .price, .dvigu n s => weight n s
  | .cause k, .word s => if k = .other then [] else causeChoices s
  | .lord, .word s => earth s
  | .known, .word s =>
      if s ∈ ["loka", "sarvaloka"] then [.overt .WaY] else earth s
  | .field .seed, .word s =>
      if s = "pAtra" then [.overt .zWan]
      else if s = "prasTa" then [.overt (inherited s)] else []
  | .givenIn k, .word s => if k = .other then [] else paymentChoices s
  | .transport _, .compound first last => loadChoices first last
  | .transport _, .word s =>
      if s = "vasna" then [.overt .Wan]
      else if s = "dravya" then [.overt .kan] else []
  | .capacity _, b => quantityChoices b
  | _, _ => []

def derive (c : Vibhakti) (r : Relation) (b : Stem) : List Outcome :=
  if c = governed r then assign r b else []

theorem candidate_iff (c : Vibhakti) (r : Relation) (b : Stem) (a : Outcome) :
    a ∈ derive c r b ↔ c = governed r ∧ a ∈ assign r b := by
  unfold derive
  split <;> simp_all

/-- In this fragment changing just the underlying case cannot preserve
any derivation for a fixed relation, even if the stem also changes. -/
theorem case_unique {c d : Vibhakti} {r : Relation} {b b' : Stem} {a a' : Outcome}
    (h : a ∈ derive c r b) (h' : a' ∈ derive d r b') : c = d :=
  ((candidate_iff ..).mp h).1.trans ((candidate_iff ..).mp h').1.symm

-- coverage: 5.1.36 | shana_three | Three purchase outcomes exactly for dvi or tri plus śāṇa among three numeral prefixes.
theorem shana_three (n : Count) (s : String) :
    derive .ins (.purchase .price) (.dvigu n s) =
      [.overt .aR, .overt .yat, .luk .WaY] ↔
    s = "SARa" ∧ (n = .dvi ∨ n = .tri) := by
  change weight n s = _ ↔ _
  by_cases h : s = "SARa"
  · subst s
    cases n <;> decide
  · simp [weight, h]

-- coverage: 5.1.37 | price_instrument | Instrumental price versus buyer or implement for the prastha example.
theorem price_instrument (c : Vibhakti) (role : PurchaseRole) :
    .overt .WaY ∈ derive c (.purchase role) (.word "prasTa") ↔
    c = .ins ∧ role = .price := by
  cases c <;> cases role <;> decide

example : derive .ins (.purchase .price) (.word "nizka") = [.overt .Wak] ∧
    derive .ins (.purchase .price) (.word "gopucCa") = [.overt .WaY] := by decide

-- coverage: 5.1.38 | cause_gate | A genitive numeral licenses kan for a connection or portent but excludes a generic cause.
theorem cause_gate (c : Vibhakti) (k : Cause) :
    .overt .kan ∈ derive c (.cause k) (.word "paYcan") ↔
    c = .gen ∧ (k = .connection ∨ k = .portent) := by
  cases c <;> cases k <;> decide

-- coverage: 5.1.39 | yat_criterion | Vowel count and three exclusion classes control yat on the sample vocabulary.
theorem yat_criterion (s : String) (hs : s ∈ causeWords) (k : Cause) (hk : k ≠ .other) :
    .overt .yat ∈ derive .gen (.cause k) (.word s) ↔
      (s = "go" ∨ nuclei s = 2) ∧ s ∉ numerals ∧ s ∉ measures ∧ s ∉ horseGroup := by
  have hi : Affix.yat ≠ inherited s := by
    unfold inherited
    split
    · decide
    · split <;> decide
  have hy : Affix.yat = causeAffix s ↔
      (s = "go" ∨ nuclei s = 2) ∧ s ∉ numerals ∧ s ∉ measures ∧ s ∉ horseGroup := by
    unfold causeAffix
    split <;> simp_all
  change .overt .yat ∈ (if k = .other then [] else causeChoices s) ↔ _
  simp only [if_neg hk, causeChoices, if_pos hs]
  split <;> simp [hy]

example : nuclei "go" = 1 ∧ nuclei "Dana" = 2 ∧ nuclei "vijaya" = 3 ∧
    causeChoices "go" = [.overt .yat] ∧ causeChoices "Dana" = [.overt .yat] ∧
    causeChoices "vijaya" = [.overt .Wak] ∧ causeChoices "paYcan" = [.overt .kan] ∧
    causeChoices "prasTa" = [.overt .WaY] ∧ causeChoices "aSva" = [.overt .Wak] := by
  decide

-- coverage: 5.1.40 | putra_addition | Putra adds cha to the two-vowel outcome, while dhana retains only yat.
theorem putra_addition (k : Cause) (hk : k ≠ .other) :
    derive .gen (.cause k) (.word "putra") = [.overt .Ca, .overt .yat] ∧
    derive .gen (.cause k) (.word "Dana") = [.overt .yat] := by
  cases k <;> first | contradiction | decide

-- coverage: 5.1.41 | ordered_cause | Genitive sarvabhūmi and pṛthivī take aṇ and añ respectively under both admitted causes.
theorem ordered_cause (k : Cause) (hk : k ≠ .other) :
    derive .gen (.cause k) (.word "sarvaBUmi") = [.overt .aR] ∧
    derive .gen (.cause k) (.word "pfTivI") = [.overt .aY] := by
  cases k <;> first | contradiction | decide

-- coverage: 5.1.42 | lord_pair | The two genitive lord readings preserve the affix pairing and exclude the locative.
theorem lord_pair (c : Vibhakti) :
    (derive c .lord (.word "sarvaBUmi") = [.overt .aR] ∧
     derive c .lord (.word "pfTivI") = [.overt .aY]) ↔ c = .gen := by
  cases c <;> decide

-- coverage: 5.1.43 | known_pair | Both affix assignments recur for known-in with locative bases.
theorem known_pair (c : Vibhakti) :
    (derive c .known (.word "sarvaBUmi") = [.overt .aR] ∧
     derive c .known (.word "pfTivI") = [.overt .aY]) ↔ c = .loc := by
  cases c <;> decide

-- coverage: 5.1.44 | loka_scope | Loka and sarvaloka gain ṭhañ only in the known-in extension of the pair.
theorem loka_scope (s : String) (h : s ∈ ["loka", "sarvaloka"]) :
    derive .loc .known (.word s) = [.overt .WaY] ∧
    derive .gen .lord (.word s) = [] ∧ derive .gen .known (.word s) = [] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> decide

-- coverage: 5.1.45 | sowing_ground | The genitive names the seed quantity in the prastha example, excluding the sower role.
theorem sowing_ground (c : Vibhakti) (role : SowingRole) :
    .overt .WaY ∈ derive c (.field role) (.word "prasTa") ↔
    c = .gen ∧ role = .seed := by
  cases c <;> cases role <;> decide

-- coverage: 5.1.46 | patra_override | In sowing, pātra overrides the inherited measure affix with ṣṭhan.
theorem patra_override :
    inherited "pAtra" = .WaY ∧
    derive .gen (.field .seed) (.word "pAtra") = [.overt .zWan] ∧
    derive .gen (.field .sower) (.word "pAtra") = [] := by decide

-- coverage: 5.1.47 | payment_case | The five payments admit a nominative amount of five, while an unlisted payment fails.
theorem payment_case (c : Vibhakti) (k : Payment) :
    .overt .kan ∈ derive c (.givenIn k) (.word "paYcan") ↔
      c = .nom ∧ k ≠ .other := by
  cases c <;> cases k <;> decide

-- coverage: 5.1.48 | portions | Dvitīya, tṛtīya and the half-coin ardha each select ṭhan for the five payments.
theorem portions (s : String) (hs : s ∈ ordinals ∨ s = "arDa")
    (k : Payment) (hk : k ≠ .other) :
    derive .nom (.givenIn k) (.word s) = [.overt .Wan] := by
  change (if k = .other then [] else paymentChoices s) = _
  simp only [if_neg hk, paymentChoices, if_pos hs]

-- coverage: 5.1.49 | bhaga_choice | Bhāga adds yat to ṭhan, unlike ardha, with both in the half-coin sense.
theorem bhaga_choice (k : Payment) (hk : k ≠ .other) :
    derive .nom (.givenIn k) (.word "BAga") =
      .overt .yat :: derive .nom (.givenIn k) (.word "arDa") := by
  simp only [derive, governed, if_pos rfl, assign, if_neg hk]
  decide

-- coverage: 5.1.50 | load_criterion | Accusative compound analysis for vaṃśa and ikṣu with final bhāra in three transport senses.
theorem load_criterion (c : Vibhakti) (v : Transport) (s t : String) :
    .overt .Wak ∈ derive c (.transport v) (.compound s t) ↔
      c = .acc ∧ (s = "vaMSa" ∨ s = "ikzu") ∧ t = "BAra" := by
  rw [candidate_iff]
  simp only [governed, assign, loadChoices, List.mem_cons, List.not_mem_nil, or_false]
  split <;> simp_all

-- coverage: 5.1.51 | price_goods | Vasna and dravya select distinct affixes for every transport verb with accusative bases.
theorem price_goods (v : Transport) :
    derive .acc (.transport v) (.word "vasna") = [.overt .Wan] ∧
    derive .acc (.transport v) (.word "dravya") = [.overt .kan] ∧
    derive .acc (.transport v) (.word "BAra") = [] := by
  cases v <;> decide

-- coverage: 5.1.52 | capacity_case | Holding, removing and cooking a prastha each require accusative and yield ṭhañ.
theorem capacity_case (c : Vibhakti) (v : Use) :
    .overt .WaY ∈ derive c (.capacity v) (.word "prasTa") ↔ c = .acc := by
  cases c <;> cases v <;> decide

-- coverage: 5.1.53 | bare_measures | Āḍhaka, ācita and pātra allow both kha and inherited ṭhañ for all three verbs.
theorem bare_measures (v : Use) (s : String) (h : s ∈ threeMeasures) :
    derive .acc (.capacity v) (.word s) = [.overt .Ka, .overt .WaY] := by
  change quantityChoices (.word s) = _
  simp only [threeMeasures, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> decide

-- coverage: 5.1.54 | dvigu_measures | Dvigu with those three finals gains ṣṭhan, retains kha and elides the residual ṭhañ.
theorem dvigu_measures (v : Use) (n : Count) (s : String) (h : s ∈ threeMeasures) :
    derive .acc (.capacity v) (.dvigu n s) = [.overt .zWan, .overt .Ka, .luk .WaY] := by
  change quantityChoices (.dvigu n s) = _
  simp only [quantityChoices, if_pos h, compoundMeasure]

-- coverage: 5.1.55 | kulija_four | A kulija dvigu also allows overt ṭhañ and thereby has a fourth outcome.
theorem kulija_four (v : Use) (n : Count) :
    derive .acc (.capacity v) (.dvigu n "kulija") =
      [.overt .zWan, .overt .Ka, .luk .WaY, .overt .WaY] ∧
    derive .acc (.capacity v) (.dvigu n "pAtra") =
      [.overt .zWan, .overt .Ka, .luk .WaY] := by
  constructor <;> rfl

theorem retained_iff_kulija (v : Use) (n : Count) (s : String) :
    .overt .WaY ∈ derive .acc (.capacity v) (.dvigu n s) ↔ s = "kulija" := by
  change .overt .WaY ∈ quantityChoices (.dvigu n s) ↔ _
  by_cases h : s = "kulija"
  · subst s
    simp only [quantityChoices]
    decide
  · simp only [quantityChoices, if_neg h]
    split <;> simp [compoundMeasure, h]

end Panini.Batch.B097
