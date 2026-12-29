import Std

/-!
# Local udātta choices in Aṣṭādhyāyī 6.2.158–177

Source and numbering follow the project's 3983 entries.
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt

We model the accent contribution of a family of rules to a *licensed*
compound. A peak is a one-based vowel number in the second member, counted
before inflection and junction sandhi. A prior result leaves the accent to
other rules. In particular, the two possibilities for the first member of
prakṣālita-mukha are both represented by prior. The functions do not
generate compounds, infer senses, or resolve competition across families.
Except for the explicit construction test in 6.2.162, the functions for
6.2.162–177 presuppose a bahuvrīhi. Only the section on kap handles a
compound-final affix.

Lexical keys are unaccented, normalized IAST citation stems. We read ai
and au as single vowels. Inputs with hiatus written identically, pluta,
or a missing vowel in a lexical member are outside the model. The lexical
samples and the counterexamples below follow the Kāśikāvṛtti on each rule.
See the corresponding numbered pages linked in each section. The heading
inside some transcriptions is offset by one. We use the rule text.
-/

namespace Panini.Batch.B142

inductive Accent where
  | peak (vowel : Nat)
  | prior
  deriving Repr, DecidableEq

/-- For counting and quantity only, collapse diphthongs to long vowel tokens. -/
def tokens : List Char → List Char
  | [] => []
  | 'a' :: 'i' :: cs => 'e' :: tokens cs
  | 'a' :: 'u' :: cs => 'o' :: tokens cs
  | c :: cs => c :: tokens cs

def shortVowels := "aiuṛḷ".toList
def longVowels := "āīūṝeo".toList

def nuclei (s : String) : Nat :=
  ((tokens s.toList).filter fun c =>
    shortVowels.contains c || longVowels.contains c).length

/-- No peak can be assigned to site zero. -/
def grant (site : Nat) (enabled optional : Bool) : List Accent :=
  if enabled && decide (0 < site) then
    if optional then [.peak site, .prior] else [.peak site]
  else [.prior]

theorem peak_iff (site i : Nat) (enabled optional : Bool) :
    .peak i ∈ grant site enabled optional ↔
      enabled = true ∧ 0 < site ∧ i = site := by
  cases enabled <;> cases optional <;> cases site <;> simp [grant]

theorem variants_iff {site : Nat} (h : 0 < site) (enabled optional : Bool) :
    (.peak site ∈ grant site enabled optional ∧ .prior ∈ grant site enabled optional) ↔
      enabled = true ∧ optional = true := by
  cases enabled <;> cases optional <;> simp [grant, h]

/-!
## 6.2.158–161, negative compounds

We take a simple nañ compound and distinguish abuse from a neutral denial.
The separate inability reading of 6.2.157 is excluded. Here proper names
have no other relevant suffix. The bare-stem list samples cārvādi, including
the Vedic restriction on rājan and ahan. Nested negatives are omitted.
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.2.158.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.2.159.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.160.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.161.htm
-/

inductive Formation where
  | ac | ka | name | krtya | uka | isnuc | khisnuc | trn | bare
  deriving Repr, DecidableEq

def caruSample := ["cāru", "sādhu", "yaudhika", "vadānya", "vikāra", "sadṛśa",
  "vikārasadṛśa", "gṛhapati", "gṛhapatika"]

def neg (left right : String) (form : Formation) (abuse vedic : Bool) : List Accent :=
  if left == "nañ" then
    let n := nuclei right
    match form with
    | .ac | .ka | .name => grant n abuse false
    | .krtya | .uka | .isnuc | .khisnuc => grant n true false
    | .trn => grant n true true
    | .bare =>
      let choice := ["anna", "tīkṣṇa", "śuci"].contains right
      let listed := caruSample.contains right || (vedic && ["rājan", "ahan"].contains right)
      grant n (choice || listed) choice
  else [.prior]

-- coverage: 6.2.158 | abusive_derivatives | Reproach after nañ with ac or ka, excluding the separate inability sense.
theorem abusive_derivatives (r : String) (h : 0 < nuclei r) (f : Formation)
    (hf : f = .ac ∨ f = .ka) (abuse vedic : Bool) :
    .peak (nuclei r) ∈ neg "nañ" r f abuse vedic ↔ abuse = true := by
  rcases hf with rfl | rfl <;> simp [neg, peak_iff, h]

-- coverage: 6.2.159 | abusive_name | Simple proper name used in reproach after nañ.
theorem abusive_name (l r : String) (h : 0 < nuclei r) (abuse vedic : Bool) :
    .peak (nuclei r) ∈ neg l r .name abuse vedic ↔ l = "nañ" ∧ abuse = true := by
  by_cases hl : l = "nañ" <;> simp [neg, peak_iff, h, hl]

-- coverage: 6.2.160 | obligatory_derivatives | Kṛtya, uka, iṣṇuc and khiṣṇuc after nañ in the simple compound.
theorem obligatory_derivatives (r : String) (h : 0 < nuclei r) (f : Formation)
    (hf : f = .krtya ∨ f = .uka ∨ f = .isnuc ∨ f = .khisnuc) (a v : Bool) :
    neg "nañ" r f a v = [.peak (nuclei r)] := by
  rcases hf with rfl | rfl | rfl | rfl <;> simp [neg, grant, h]

-- coverage: 6.2.161 | optional_negative | Exactly tṛn derivatives and the three listed bare stems yield both branches in this sample.
theorem optional_negative (r : String) (h : 0 < nuclei r) (f : Formation) (a v : Bool) :
    (.peak (nuclei r) ∈ neg "nañ" r f a v ∧ .prior ∈ neg "nañ" r f a v) ↔
      f = .trn ∨ (f = .bare ∧ r ∈ ["anna", "tīkṣṇa", "śuci"]) := by
  have absorb (p q : Prop) : ((p ∨ q) ∧ p) ↔ p :=
    ⟨fun t => t.2, fun hp => ⟨Or.inl hp, hp⟩⟩
  cases f <;> simp only [neg, beq_self_eq_true, ↓reduceIte, variants_iff h]
  all_goals simp [absorb]

example :
    neg "nañ" "paca" .ac true false = [.peak 2] ∧
    neg "nañ" "vikṣipa" .ka true false = [.peak 3] ∧
    neg "nañ" "devadatta" .name true false = [.peak 4] ∧
    neg "nañ" "devadatta" .name false false = [.prior] ∧
    neg "nañ" "yaudhika" .bare false false = [.peak 3] ∧
    neg "nañ" "rājan" .bare false true = [.peak 2] ∧
    neg "nañ" "rājan" .bare false false = [.prior] ∧
    neg "nañ" "śuci" .bare false false = [.peak 2, .prior] := by decide

/-!
## 6.2.162–166, counting, names and separation

The pūraṇa derivatives here are dvitīya and tṛtīya. The number words are
the four found in the examples for stana. For 6.2.165 we follow the
Kāśikā's exclusion of a seer's name with mitra. In 6.2.166 the first
member must mean the intervening object.
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.2.162.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.163.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.164.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.165.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.166.htm
-/

inductive Counting where
  | actions | objects | prominence
  deriving Repr, DecidableEq

def countAccent (l r : String) (bahuvrihi : Bool) (use : Counting) : List Accent :=
  grant (nuclei r) (bahuvrihi && ["idam", "etad", "tad"].contains l &&
    ["prathama", "dvitīya", "tṛtīya"].contains r && use == .actions) false

-- coverage: 6.2.162 | counting_iff | Action counting with idam, etad or tad and one of the first three ordinals in a bahuvrīhi.
theorem counting_iff (l r : String) (h : 0 < nuclei r) (b : Bool) (c : Counting) :
    .peak (nuclei r) ∈ countAccent l r b c ↔
      b = true ∧ l ∈ ["idam", "etad", "tad"] ∧
      r ∈ ["prathama", "dvitīya", "tṛtīya"] ∧ c = .actions := by
  simp [countAccent, peak_iff, h, and_assoc]

example :
    countAccent "idam" "prathama" true .actions = [.peak 3] ∧
    countAccent "tad" "dvitīya" true .actions = [.peak 3] ∧
    countAccent "etad" "tṛtīya" true .actions = [.peak 3] ∧
    countAccent "idam" "prathama" true .objects = [.prior] ∧
    countAccent "idam" "prathama" true .prominence = [.prior] ∧
    countAccent "idam" "prathama" false .actions = [.prior] ∧
    countAccent "yad" "prathama" true .actions = [.prior] ∧
    countAccent "tad" "bahu" true .actions = [.prior] := by decide

def numerals := ["dvi", "tri", "catur", "aṣṭa"]

def stana (l r : String) (vedic : Bool) : List Accent :=
  grant (nuclei r) (numerals.contains l && r == "stana") vedic

-- coverage: 6.2.163 | stana_speech | Obligatory second vowel of stana after four numeral stems outside the Vedic option.
theorem stana_speech (l : String) (hl : l ∈ numerals) :
    stana l "stana" false = [.peak 2] := by
  simp [stana, hl, grant, show nuclei "stana" = 2 by decide]

-- coverage: 6.2.164 | stana_option_iff | The Vedic register adds the prior-accent branch only in the licensed numeral and stana construction.
theorem stana_option_iff (l r : String) (h : 0 < nuclei r) (v : Bool) :
    (.peak (nuclei r) ∈ stana l r v ∧ .prior ∈ stana l r v) ↔
      l ∈ numerals ∧ r = "stana" ∧ v = true := by
  simp only [stana, variants_iff h]
  simp [and_assoc]

example :
    stana "catur" "stana" true = [.peak 2, .prior] ∧
    stana "darśanīya" "stana" false = [.prior] ∧
    stana "dvi" "śiras" true = [.prior] := by decide

inductive Naming where
  | common | proper | rsi
  deriving Repr, DecidableEq

def nameAccent (r : String) (use : Naming) : List Accent :=
  grant (nuclei r) (use != .common &&
    (r == "ajina" || (r == "mitra" && use != .rsi))) false

-- coverage: 6.2.165 | naming_contrast | Name versus description for mitra and ajina including the seer restriction on mitra.
theorem naming_contrast (u : Naming) :
    (.peak 2 ∈ nameAccent "mitra" u ↔ u = .proper) ∧
    (.peak 3 ∈ nameAccent "ajina" u ↔ u ≠ .common) := by
  cases u <;> decide

def intervening (r : String) (separator : Bool) : List Accent :=
  grant (nuclei r) (r == "antara" && separator) false

-- coverage: 6.2.166 | separator_iff | Antara with the first member denoting an intervening object, excluding mere difference.
theorem separator_iff (r : String) (separator : Bool) :
    .peak 3 ∈ intervening r separator ↔ r = "antara" ∧ separator = true := by
  by_cases hr : r = "antara" <;>
    simp [intervening, peak_iff, hr, show nuclei "antara" = 3 by decide]

/-!
## 6.2.167–169, mukha

The body-part sense is distinct from a building's front. The lexical
prohibition takes precedence over comparison even for go, muṣṭi and
vatsa, as stated at the end of the Kāśikā on 6.2.168.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.167.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.168.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.2.169.htm
-/

inductive LeftKind where
  | indeclinable | direction | nistha | ordinary
  deriving Repr, DecidableEq

def exclusions := ["go", "mahat", "sthūla", "muṣṭi", "pṛthu", "vatsa"]

def mukha (l : String) (kind : LeftKind) (anatomical comparison : Bool) : List Accent :=
  let blocked := kind == .indeclinable || kind == .direction || exclusions.contains l
  grant (nuclei "mukha") (anatomical && !blocked) (kind == .nistha || comparison)

-- coverage: 6.2.167 | ordinary_mukha | A non-comparative ordinary first member and anatomical mukha outside the lexical exclusions.
theorem ordinary_mukha (l : String) (h : l ∉ exclusions) (body : Bool) :
    mukha l .ordinary body false = if body then [.peak 2] else [.prior] := by
  cases body <;> simp [mukha, grant, h, show nuclei "mukha" = 2 by decide]

-- coverage: 6.2.168 | exclusion_wins | Indeclinables, directions and six lexical exceptions override the comparison option.
theorem exclusion_wins (l : String) (k : LeftKind) (comparison : Bool)
    (h : k = .indeclinable ∨ k = .direction ∨ l ∈ exclusions) :
    mukha l k true comparison = [.prior] := by
  rcases h with rfl | rfl | h <;> simp [mukha, grant, *]

-- coverage: 6.2.169 | mukha_choices | Anatomical mukha after non-excluded niṣṭhā forms or comparison standards.
theorem mukha_choices (l : String) (k : LeftKind) (body comparison : Bool)
    (hl : l ∉ exclusions) (hi : k ≠ .indeclinable) (hd : k ≠ .direction) :
    (.peak 2 ∈ mukha l k body comparison ∧ .prior ∈ mukha l k body comparison) ↔
      body = true ∧ (k = .nistha ∨ comparison = true) := by
  simp only [mukha, show nuclei "mukha" = 2 by decide,
    variants_iff (show 0 < 2 by decide)]
  simp [hl, hi, hd]

example :
    mukha "bhadra" .ordinary true false = [.peak 2] ∧
    mukha "dīrgha" .ordinary false false = [.prior] ∧
    mukha "go" .ordinary true true = [.prior] ∧
    mukha "muṣṭi" .ordinary true true = [.prior] ∧
    mukha "vatsa" .ordinary true true = [.prior] ∧
    mukha "siṃha" .ordinary true true = [.peak 2, .prior] ∧
    mukha "prakṣālita" .nistha true false = [.peak 2, .prior] := by decide

/-!
## 6.2.170–171, kta

A garment is separated from other jāti nouns. We sample sukhādi with
sukha and duḥkha. The kta analysis is supplied independently of the
spelling. Thus a mere final string ta is insufficient.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.170.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.171.htm
-/

inductive FirstSense where
  | species | covering | time | other
  deriving Repr, DecidableEq

def ktaFirst (l : String) (s : FirstSense) : Bool :=
  match s with
  | .covering => false
  | .species | .time => true
  | .other => ["sukha", "duḥkha"].contains l

def ktaExclusions := ["kṛta", "mita", "pratipanna"]

def participle (l r : String) (s : FirstSense) (kta : Bool) : List Accent :=
  grant (nuclei r) (kta && ktaFirst l s && !ktaExclusions.contains r) (r == "jāta")

-- coverage: 6.2.170 | kta_peak_iff | Kta after a non-covering class term, time term or two sukhādi words, excluding three participles.
theorem kta_peak_iff (l r : String) (s : FirstSense) (kta : Bool) (i : Nat) :
    .peak i ∈ participle l r s kta ↔
      kta = true ∧ (s = .species ∨ s = .time ∨
      (s = .other ∧ l ∈ ["sukha", "duḥkha"])) ∧
      r ∉ ktaExclusions ∧ 0 < nuclei r ∧ i = nuclei r := by
  cases s <;> simp [participle, peak_iff, ktaFirst, and_assoc]

-- coverage: 6.2.171 | jata_option | Jāta alone admits the prior branch alongside the final peak under the kta conditions.
theorem jata_option (l r : String) (s : FirstSense) (kta : Bool) (h : 0 < nuclei r) :
    (.peak (nuclei r) ∈ participle l r s kta ∧ .prior ∈ participle l r s kta) ↔
      kta = true ∧ ktaFirst l s = true ∧ r = "jāta" := by
  by_cases hr : r = "jāta"
  · subst r
    simp only [participle, variants_iff h]
    simp [show "jāta" ∉ ktaExclusions by decide]
  · simp only [participle, variants_iff h]
    simp [hr]

example :
    participle "surā" "pīta" .species true = [.peak 2] ∧
    participle "vastra" "channa" .covering true = [.prior] ∧
    participle "māsa" "jāta" .time true = [.peak 2, .prior] ∧
    participle "sukha" "jāta" .other true = [.peak 2, .prior] ∧
    participle "duḥkha" "jāta" .other false = [.prior] := by decide

/-!
## 6.2.172–176, nañ, su and bahu

Without kap we omit all other compound-final affixes. With kap we handle
polysyllabic, vowel-final stems only. The added ka supplies a further
vowel, so a peak on the last stem vowel is immediately before kap. A
short ending moves the peak one vowel farther left. An empty result
reports an unsupported kap shape, including the disputed monosyllable
case. Transfer from nañ to bahu is limited to this series. The open
guṇādi group is sampled by the five examples in the Kāśikā.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.172.htm
https://brijs.github.io/ashtadhyayi-explorer/sutra/6.2.173/
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.2.174.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.175.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.176.htm
-/

inductive Ending where
  | short | long | other
  deriving Repr, DecidableEq

def ending (s : String) : Ending :=
  match (tokens s.toList).getLast? with
  | none => .other
  | some c =>
    if shortVowels.contains c then .short
    else if longVowels.contains c then .long
    else .other

inductive Initial where
  | nanj | su | bahu (manyOfRight component : Bool) | other
  deriving Repr, DecidableEq

def gunaSample := ["guṇa", "akṣara", "chandas", "sūkta", "adhyāya"]

def eligible (p : Initial) (r : String) : Bool :=
  match p with
  | .nanj | .su => true
  | .bahu many part => many && !(part && gunaSample.contains r)
  | .other => false

def place (p : Initial) (r : String) (kap : Bool) : List Accent :=
  let n := nuclei r
  let on := eligible p r
  if kap then
    if n < 2 then [] else
    match ending r with
    | .short => grant (n - 1) on false
    | .long => grant n on false
    | .other => []
  else grant n on false

-- coverage: 6.2.172 | simple_end | Nañ or su with a vocalic second member and no compound-final affix.
theorem simple_end (p : Initial) (r : String) (hp : p = .nanj ∨ p = .su)
    (h : 0 < nuclei r) : place p r false = [.peak (nuclei r)] := by
  rcases hp with rfl | rfl <;> simp [place, eligible, grant, h]

-- coverage: 6.2.173 | immediately_before_kap | Nañ or su with a polysyllabic long-vowel-final second member before kap.
theorem immediately_before_kap (p : Initial) (r : String) (hp : p = .nanj ∨ p = .su)
    (h : 2 ≤ nuclei r) (e : ending r = .long) :
    place p r true = [.peak (nuclei r)] := by
  have hn : 0 < nuclei r := by omega
  rcases hp with rfl | rfl <;> simp [place, eligible, e, grant, hn, Nat.not_lt.mpr h]

-- coverage: 6.2.174 | short_kap_shift | Polysyllabic short-vowel-final second member moves one vowel left compared with the form without kap.
theorem short_kap_shift (p : Initial) (r : String) (hp : p = .nanj ∨ p = .su)
    (h : 2 ≤ nuclei r) (e : ending r = .short) :
    place p r true = [.peak (nuclei r - 1)] ∧ .peak (nuclei r) ∉ place p r true := by
  have hn : 0 < nuclei r - 1 := by omega
  have ne : nuclei r ≠ nuclei r - 1 := by omega
  rcases hp with rfl | rfl <;> simp [place, eligible, e, grant, hn, ne, Nat.not_lt.mpr h]

-- coverage: 6.2.175 | bahu_transfer | Multiplicity of the second member transfers both kap placements and the simple accent outside the part exception.
theorem bahu_transfer (r : String) (kap part : Bool)
    (h : part = false ∨ r ∉ gunaSample) :
    place (.bahu true part) r kap = place .nanj r kap := by
  rcases h with h | h <;> simp [place, eligible, h]

-- coverage: 6.2.176 | component_contrast | Five guṇādi entries after bahu lose the simple final accent when denoting components.
theorem component_contrast (r : String) (hr : r ∈ gunaSample) (hn : 0 < nuclei r) :
    place (.bahu true true) r false = [.prior] ∧
    place (.bahu true false) r false = [.peak (nuclei r)] := by
  simp [place, eligible, hr, grant, hn]

/-- In the supported kap cases the added vowel can never be selected. -/
theorem peak_within_base (p : Initial) (r : String) (i : Nat)
    (h : .peak i ∈ place p r true) : 0 < i ∧ i ≤ nuclei r := by
  by_cases hn : nuclei r < 2
  · simp [place, hn] at h
  · cases he : ending r <;> simp [place, hn, he, peak_iff] at h <;> omega

example :
    place .nanj "yava" false = [.peak 2] ∧
    place .nanj "yava" true = [.peak 1] ∧
    place .su "vrīhi" true = [.peak 1] ∧
    place .su "kumārī" true = [.peak 3] ∧
    place (.bahu true false) "kumārī" true = [.peak 3] ∧
    place (.bahu true false) "māṣa" true = [.peak 1] ∧
    place (.bahu false false) "manas" false = [.prior] ∧
    place (.bahu true true) "guṇa" false = [.prior] ∧
    place (.bahu true false) "guṇa" false = [.peak 2] ∧
    place .su "jña" true = [] := by decide

/-!
## 6.2.177, enduring bodily configuration

We take pra, ud and vi in their preverb uses. Constancy concerns the
configuration expressed by the compound, as in pra-pṛṣṭha compared
with the temporarily raised arm of ud-bāhu.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.177.htm
-/

def bodily (l r : String) (part constant : Bool) : List Accent :=
  grant (nuclei r) (["pra", "ud", "vi"].contains l && part && constant && r != "parśu") false

-- coverage: 6.2.177 | bodily_iff | Pra, ud and vi in preverb use require a constant bodily configuration and exclude parśu.
theorem bodily_iff (l r : String) (part constant : Bool) (h : 0 < nuclei r) :
    .peak (nuclei r) ∈ bodily l r part constant ↔
      l ∈ ["pra", "ud", "vi"] ∧ part = true ∧ constant = true ∧ r ≠ "parśu" := by
  simp [bodily, peak_iff, h, and_assoc]

example :
    bodily "pra" "pṛṣṭha" true true = [.peak 2] ∧
    bodily "pra" "lalāṭa" true true = [.peak 3] ∧
    bodily "darśanīya" "lalāṭa" true true = [.prior] ∧
    bodily "pra" "śākhā" false true = [.prior] ∧
    bodily "ud" "bāhu" true false = [.prior] ∧
    bodily "vi" "parśu" true true = [.prior] := by decide

end Panini.Batch.B142
