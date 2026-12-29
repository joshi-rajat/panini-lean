import Std

/-!
# Aṣṭādhyāyī 5.2.40–59 — quantities, parts and ordinals

Pinned text in ashtadhyayi-com/data at 1ad4bfdf66bf73763e4be689d37382e46288bfe4,
rows 2061–2080. The readings, examples and restrictions follow the Kāśikāvṛtti
ad 5.2.40–59, including its discussion of the vārttikas on 45–47.
* https://www.ashtadhyayi.com/kashika/19
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.40.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.45.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.46.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.47.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.52.htm
  (also prints the Kāśikā on 53)
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.58.htm

Local models take the relevant case relations and the choice to derive a
taddhita as given. They compute affix choices, with illustrative ordinal
stems in IAST. No general sandhi, inflection or accent calculus is assumed.
The lexicon of cardinals is intentionally small. Entries in a list represent
alternatives, with no preference implied by the ordering.
-/

namespace Panini.Batch.B104

/-! ## 40–41. Affix selection and replacement are separate stages. -/

inductive Pronoun where
  | kim | idam | yad | tad
  deriving DecidableEq, Repr

inductive Measure where
  | vatup | dati
  deriving DecidableEq, Repr

inductive Use where
  | magnitude | howMany | reproach
  deriving DecidableEq, Repr

/-- The input is the measure relation of 5.2.39–41. The last two uses are
contrasting uses of kim. General magnitude includes the two controls yad, tad. -/
def measures (b : Pronoun) : Use → List Measure
  | .magnitude => [.vatup]
  | .howMany => if b = .kim then [.dati, .vatup] else []
  | .reproach => []

/-- Technical affix spelling, retaining markers and treating gh as one sound.
This stage precedes further changes leading to kiyān and iyān. -/
def affixSounds (b : Pronoun) : Measure → List String
  | .vatup => (if b = .kim ∨ b = .idam then "gh" else "v") :: ["a", "t", "u", "p"]
  | .dati => ["ḍ", "a", "t", "i"]

def quantity (b : Pronoun) (u : Use) : List (List String) :=
  (measures b u).map (affixSounds b)

-- coverage: 5.2.40 | gh_substitution | Exactly kim and idam change the initial v of vatup to gh, preserving the remaining sounds
theorem gh_substitution (b : Pronoun) (m : Measure) :
    affixSounds b m = ["gh", "a", "t", "u", "p"] ↔
      m = .vatup ∧ (b = .kim ∨ b = .idam) := by
  cases b <;> cases m <;> decide

-- coverage: 5.2.41 | numeric_question | Only a genuine count question with kim offers both ḍati and the modified vatup in the modeled readings
theorem numeric_question (b : Pronoun) (u : Use) :
    quantity b u = [["ḍ", "a", "t", "i"], ["gh", "a", "t", "u", "p"]] ↔
      b = .kim ∧ u = .howMany := by
  cases b <;> cases u <;> decide

theorem reproach_is_excluded : quantity .kim .reproach = [] := rfl

/-! ## The shared numeral inventory

A tens compound in this fragment has either no first member or eka.
The distinction between numeral-initial compounds and simple words is
used again in 49, 50, 57 and 58. -/

inductive Decade where
  | ten | twenty | thirty | forty | sixty | seventy
  deriving DecidableEq, Repr

def Decade.value : Decade → Nat
  | .ten => 10
  | .twenty => 20
  | .thirty => 30
  | .forty => 40
  | .sixty => 60
  | .seventy => 70

inductive Count where
  | dvi | tri | catur | pancan | sas | saptan
  | tens (withEka : Bool) (d : Decade)
  | sata | dvisata | sahasra
  deriving DecidableEq, Repr

def Count.value : Count → Nat
  | .dvi => 2
  | .tri => 3
  | .catur => 4
  | .pancan => 5
  | .sas => 6
  | .saptan => 7
  | .tens e d => d.value + (if e then 1 else 0)
  | .sata => 100
  | .dvisata => 200
  | .sahasra => 1000

def Count.numeralInitial : Count → Bool
  | .tens e _ => e
  | .dvisata => true
  | _ => false

def Count.endsN : Count → Bool
  | .pancan | .saptan | .tens _ .ten => true
  | _ => false

/-! ## 42–44. A whole identified by its list of constituent parts

The type of a part is arbitrary, so a part can itself be a collection.
Ayac is recorded as a replacement of tayap. The accent flag records only
the special initial udātta prescription of 44. -/

inductive PartWord where
  | numeral (n : Count)
  | ubha
  deriving DecidableEq, Repr

def PartWord.size : PartWord → Nat
  | .numeral n => n.value
  | .ubha => 2

inductive Tayap where
  | unchanged | ayac (initialUdatta : Bool)
  deriving DecidableEq, Repr

def whole {α : Type} (b : PartWord) (parts : List α) : List Tayap :=
  if parts.length = b.size then
    match b with
    | .numeral .dvi | .numeral .tri => [.unchanged, .ayac false]
    | .ubha => [.ayac true]
    | _ => [.unchanged]
  else []

-- coverage: 5.2.42 | tayap_matches | The unreplaced tayap is available for numeral bases exactly at the whole's observed number of parts
theorem tayap_matches {α : Type} (n : Count) (parts : List α) :
    .unchanged ∈ whole (.numeral n) parts ↔ parts.length = n.value := by
  cases n <;> simp [whole, PartWord.size]

-- coverage: 5.2.43 | optional_ayac | Both unreplaced tayap and ordinary ayac are available exactly for dvi or tri with matching parts
theorem optional_ayac {α : Type} (n : Count) (parts : List α) :
    whole (.numeral n) parts = [.unchanged, .ayac false] ↔
      parts.length = n.value ∧ (n = .dvi ∨ n = .tri) := by
  cases n <;> simp [whole, PartWord.size]
  all_goals split <;> simp

-- coverage: 5.2.44 | ubha_ayac | For two parts ubha requires the initial-udātta substitute and has no unchanged option
theorem ubha_ayac {α : Type} (parts : List α) :
    whole .ubha parts = if parts.length = 2 then [.ayac true] else [] := by
  simp [whole, PartWord.size]

theorem two_groups_are_two_parts :
    whole .ubha [["a", "b"], ["c", "d", "e"]] = [.ayac true] ∧
    whole .ubha ["a", "b", "c", "d", "e"] = [] := by decide

/-! ## 45–47. Surplus and price

The surplus is calculated in whole units. Following the Kāśikā, only a
hundred or thousand of the same kind is used as the reference quantity.
The go- compounds stand for the rejected non-numeral analyses in 46.
The special nested analysis of śatasahasra is outside the fragment. -/

inductive Affix where
  | da | mayat | cha
  deriving DecidableEq, Repr

inductive ExcessWord where
  | number (n : Count)
  | goCompound (d : Decade)
  deriving DecidableEq, Repr

def excessSize : ExcessWord → Option Nat
  | .number (.tens true .ten) => some (Count.tens true .ten).value
  | .number (.tens e .twenty) => some (Count.tens e .twenty).value
  | .number (.tens e .thirty) => some (Count.tens e .thirty).value
  | .number (.tens e .forty) => some (Count.tens e .forty).value
  | _ => none

/-- A nominative excess relative to a locative reference. Unit labels are
compared independently of the number. -/
def surplus (b : ExcessWord) (reference observed : Nat) (refUnit extraUnit : String) :
    Option Affix := do
  let increase ← excessSize b
  if (reference = 100 ∨ reference = 1000) ∧ refUnit = extraUnit ∧
      observed = reference + increase then
    some .da
  else none

-- coverage: 5.2.45 | dasan_excess | With bare daśan versus ekādaśan, ḍa requires the compound, a matching excess, equal units and a hundred or thousand as reference
theorem dasan_excess (e : Bool) (r total : Nat) (u v : String) :
    surplus (.number (.tens e .ten)) r total u v = some .da ↔
      e = true ∧ (r = 100 ∨ r = 1000) ∧ u = v ∧ total = r + 11 := by
  cases e <;> simp [surplus, excessSize, Count.value, Decade.value]

-- coverage: 5.2.46 | extended_excess | Numeral viṃśati, triṃśat and catvāriṃśat with or without eka inherit the same surplus conditions
theorem extended_excess (d : Decade) (hd : d = .twenty ∨ d = .thirty ∨ d = .forty)
    (e : Bool) (r total : Nat) (u v : String) :
    surplus (.number (.tens e d)) r total u v = some .da ↔
      (r = 100 ∨ r = 1000) ∧ u = v ∧ total = r + (Count.tens e d).value := by
  rcases hd with rfl | rfl | rfl <;> simp [surplus, excessSize]

theorem excess_controls :
    surplus (.goCompound .thirty) 100 130 "go" "go" = none ∧
    surplus (.number .pancan) 100 105 "go" "go" = none ∧
    surplus (.number (.tens true .ten)) 100 111 "kārṣāpaṇa" "māṣa" = none ∧
    surplus (.number (.tens true .twenty)) 100 121 "go" "go" = some .da := by decide

inductive Purpose where
  | exchange | cooking
  deriving DecidableEq, Repr

/-- Direct price reading of 47. A list gives the sizes of the portions
offered in payment, measured in fixed units. The other commodity is counted
in whole portions. The recorded converse usage (nimeya) is left aside. -/
def price (use : Purpose) (numeral goods unit : Nat) (payment : List Nat) : Option Affix :=
  if use = .exchange ∧ goods = 1 ∧ 1 < numeral ∧ 0 < unit ∧
      payment = List.replicate numeral unit then some .mayat else none

-- coverage: 5.2.47 | equal_portions | Pricing one portion in two or more equal positive portions, with the numeral checked against the payment
theorem equal_portions (n goods unit : Nat) (hu : 0 < unit) (u : Purpose) :
    price u n goods unit (List.replicate n unit) = some .mayat ↔
      u = .exchange ∧ goods = 1 ∧ 2 ≤ n := by
  simp [price, hu] <;> omega

theorem accepted_payment (n goods unit : Nat) (u : Purpose) (p : List Nat)
    (h : price u n goods unit p = some .mayat) :
    p.length = n ∧ p.sum = n * unit ∧ goods < p.length := by
  simp [price] at h
  obtain ⟨_, rfl, hn, _, rfl⟩ := h
  simp [hn]

theorem excluded_prices :
    price .exchange 2 1 4 [4, 3] = none ∧
    price .exchange 2 1 4 [4] = none ∧
    price .exchange 2 3 4 [4, 4] = none ∧
    price .cooking 2 1 4 [4, 4] = none ∧
    price .exchange 1 1 4 [4] = none := by decide

/-! ## 48–58. Ordinal formation

The selector distinguishes an augment of ḍaṭ (49, 50, 56–58) from an
augment of the base before ḍaṭ (51–53). Tīya displaces ḍaṭ altogether.
The rendering step uses stored stem allomorphs for local transparency.
It illustrates final results without deriving the later phonological rules.
The alternatives for catur discussed in a vārttika are outside this model. -/

inductive Register where
  | common | vedic
  deriving DecidableEq, Repr

inductive DatAugment where
  | mat | that | tamat
  deriving DecidableEq, Repr

inductive BaseAugment where
  | thuk | tithuk | ithuk
  deriving DecidableEq, Repr

inductive Plan where
  | bareDat
  | onDat (a : DatAugment)
  | onBase (a : BaseAugment)
  | tiya
  deriving DecidableEq, Repr

inductive VatuStem where
  | yavat | tavat | etavat
  deriving DecidableEq, Repr

inductive Period where
  | masa | ardhamasa | samvatsara
  deriving DecidableEq, Repr

inductive OrdinalBase where
  | cardinal (n : Count)
  | kati | katipaya
  | bahu | puga | gana | sangha
  | vatu (b : VatuStem)
  | period (p : Period)
  deriving DecidableEq, Repr

def regular (n : Count) (r : Register) : List Plan :=
  if 100 ≤ n.value ∨ (60 ≤ n.value ∧ n.numeralInitial = false) then
    [.onDat .tamat]
  else if 20 ≤ n.value then
    [.bareDat, .onDat .tamat]
  else if n.endsN && !n.numeralInitial then
    if r = .vedic then [.onDat .mat, .onDat .that] else [.onDat .mat]
  else [.bareDat]

/-- Input already has the completion reading. Periods and the additional
lexical bases are licensed here without declaring them all to be numerals. -/
def plans (b : OrdinalBase) (r : Register) : List Plan :=
  match b with
  | .cardinal .dvi | .cardinal .tri => [.tiya]
  | .cardinal .catur | .cardinal .sas | .kati | .katipaya => [.onBase .thuk]
  | .bahu | .puga | .gana | .sangha => [.onBase .tithuk]
  | .vatu _ => [.onBase .ithuk]
  | .period _ => [.onDat .tamat]
  | .cardinal n => regular n r

/-- Stems before the longer tama and before the short a respectively. -/
def Decade.stems : Decade → String × String
  | .ten => ("daśan", "daś")
  | .twenty => ("viṃśati", "viṃś")
  | .thirty => ("triṃśat", "triṃś")
  | .forty => ("catvāriṃśat", "catvāriṃś")
  | .sixty => ("ṣaṣṭi", "ṣaṣṭ")
  | .seventy => ("saptati", "saptat")

def lead (e : Bool) (d : Decade) : String :=
  if e then (if d = .ten then "ekā" else "eka") else ""

def Count.stem : Count → String
  | .dvi => "dvi"
  | .tri => "tri"
  | .catur => "catur"
  | .pancan => "pañcan"
  | .sas => "ṣaṣ"
  | .saptan => "saptan"
  | .tens e d => lead e d ++ d.stems.1
  | .sata => "śata"
  | .dvisata => "dviśata"
  | .sahasra => "sahasra"

def VatuStem.stem : VatuStem → String
  | .yavat => "yāvat"
  | .tavat => "tāvat"
  | .etavat => "etāvat"

def OrdinalBase.stem : OrdinalBase → String
  | .cardinal n => n.stem
  | .kati => "kati"
  | .katipaya => "katipaya"
  | .bahu => "bahu"
  | .puga => "pūga"
  | .gana => "gaṇa"
  | .sangha => "saṅgha"
  | .vatu b => b.stem
  | .period .masa => "māsa"
  | .period .ardhamasa => "ardhamāsa"
  | .period .samvatsara => "saṃvatsara"

/-- Render only a plan selected by plans. For the n-final words before
ma/tha the final n is removed. The ḍaṭ without augment uses the cut stem.
The retroflex in ṣaṣṭha and the vocalization in tṛtīya are local mappings. -/
def render (b : OrdinalBase) : Plan → String
  | .bareDat =>
    match b with
    | .cardinal (.tens e d) => lead e d ++ d.stems.2 ++ "a"
    | _ => b.stem ++ "a"
  | .onDat .mat => b.stem.dropRight 1 ++ "ma"
  | .onDat .that => b.stem.dropRight 1 ++ "tha"
  | .onDat .tamat => b.stem ++ "tama"
  | .onBase .thuk => b.stem ++ (if b = .cardinal .sas then "ṭha" else "tha")
  | .onBase .tithuk => b.stem ++ "titha"
  | .onBase .ithuk => b.stem ++ "itha"
  | .tiya => (if b = .cardinal .tri then "tṛ" else b.stem) ++ "tīya"

def forms (b : OrdinalBase) (r : Register) : List String :=
  (plans b r).map (render b)

/-- The incoming member must complete this many by joining those already
counted. This is the arithmetic reading, excluding literal filling of a vessel. -/
def nextMember (n : Count) (prior : Nat) (r : Register) : List String :=
  if prior + 1 = n.value then forms (.cardinal n) r else []

theorem regular_nonempty (n : Count) (r : Register) : regular n r ≠ [] := by
  unfold regular
  repeat' first | split | simp

theorem cardinal_nonempty (n : Count) (r : Register) :
    plans (.cardinal n) r ≠ [] := by
  cases n <;> simp [plans, regular_nonempty]

-- coverage: 5.2.48 | completion | A count advances by exactly one and ekādaśan takes the unaugmented ordinal ḍaṭ in either register
theorem completion (n : Count) (prior : Nat) (r : Register) :
    (nextMember n prior r ≠ [] ↔ prior + 1 = n.value) ∧
    plans (.cardinal (.tens true .ten)) r = [.bareDat] ∧
    nextMember (.tens true .ten) 10 r = ["ekādaśa"] := by
  refine ⟨?_, rfl, rfl⟩
  by_cases h : prior + 1 = n.value <;> simp [nextMember, h, forms, cardinal_nonempty]

-- coverage: 5.2.49 | mat_condition | The ḍaṭ augment maṭ occurs exactly on n-final cardinals without a numeral first member in the inventory
theorem mat_condition (n : Count) (r : Register) :
    .onDat .mat ∈ plans (.cardinal n) r ↔
      n.endsN = true ∧ n.numeralInitial = false := by
  cases n
  case tens e d => cases e <;> cases d <;> cases r <;> decide
  all_goals cases r <;> decide

-- coverage: 5.2.50 | vedic_alternative | Thaṭ is a Vedic alternative to maṭ precisely on the same restricted n-final domain
theorem vedic_alternative (n : Count) (r : Register) :
    .onDat .that ∈ plans (.cardinal n) r ↔
      r = .vedic ∧ .onDat .mat ∈ plans (.cardinal n) r := by
  cases n
  case tens e d => cases e <;> cases d <;> cases r <;> decide
  all_goals cases r <;> decide

theorem nasals_and_compounds :
    nextMember .pancan 4 .common = ["pañcama"] ∧
    nextMember .pancan 4 .vedic = ["pañcama", "pañcatha"] ∧
    nextMember .saptan 6 .vedic = ["saptama", "saptatha"] ∧
    nextMember (.tens true .ten) 10 .vedic = ["ekādaśa"] ∧
    nextMember (.tens true .ten) 11 .vedic = [] := by decide

/-- The regular numerical procedure has no stem augment, even in the
Vedic case where a suffix augment can give the same audible tha. -/
theorem regular_no_stem_augment (n : Count) (r : Register) (a : BaseAugment) :
    .onBase a ∉ regular n r := by
  unfold regular
  repeat' first | split | simp

-- coverage: 5.2.51 | thuk_domain | The stem augment thuk before ḍaṭ is restricted to ṣaṣ, kati, katipaya and catur in the inventory
theorem thuk_domain (b : OrdinalBase) (r : Register) :
    .onBase .thuk ∈ plans b r ↔
      b = .cardinal .sas ∨ b = .kati ∨ b = .katipaya ∨ b = .cardinal .catur := by
  cases b
  case cardinal n => cases n <;> simp [plans, regular_no_stem_augment]
  all_goals simp [plans]

-- coverage: 5.2.52 | tithuk_domain | Only bahu, pūga, gaṇa and saṅgha take the stem augment tithuk in the inventory
theorem tithuk_domain (b : OrdinalBase) (r : Register) :
    .onBase .tithuk ∈ plans b r ↔
      b = .bahu ∨ b = .puga ∨ b = .gana ∨ b = .sangha := by
  cases b
  case cardinal n => cases n <;> simp [plans, regular_no_stem_augment]
  all_goals simp [plans]

-- coverage: 5.2.53 | ithuk_derivation | For yāvat, tāvat and etāvat the stem receives ithuk before ḍaṭ, yielding a single ordinal stem
theorem ithuk_derivation (b : OrdinalBase) (r : Register) :
    .onBase .ithuk ∈ plans b r ↔
      ∃ v, b = .vatu v ∧ forms b r = [v.stem ++ "itha"] := by
  cases b
  case cardinal n => cases n <;> simp [plans, regular_no_stem_augment]
  case vatu v => exact ⟨fun _ => ⟨v, rfl, rfl⟩, fun _ => by simp [plans]⟩
  all_goals simp [plans]

theorem base_augment_examples :
    forms (.cardinal .sas) .common = ["ṣaṣṭha"] ∧
    forms (.cardinal .catur) .common = ["caturtha"] ∧
    forms .katipaya .common = ["katipayatha"] ∧
    forms .puga .common = ["pūgatitha"] ∧
    forms (.vatu .tavat) .common = ["tāvatitha"] := by decide

-- coverage: 5.2.54 | second_member | Tīya excludes ḍaṭ for dvi and yields dvitīya precisely after one member
theorem second_member (r : Register) (k : Nat) :
    plans (.cardinal .dvi) r = [.tiya] ∧
    (nextMember .dvi k r = ["dvitīya"] ↔ k = 1) := by
  refine ⟨rfl, ?_⟩
  have h : forms (.cardinal .dvi) r = ["dvitīya"] := rfl
  simp [nextMember, h, Count.value]

-- coverage: 5.2.55 | third_member | Tīya with the tri to tṛ change yields tṛtīya precisely after two members
theorem third_member (r : Register) (k : Nat) :
    plans (.cardinal .tri) r = [.tiya] ∧
    (nextMember .tri k r = ["tṛtīya"] ↔ k = 2) := by
  refine ⟨rfl, ?_⟩
  have h : forms (.cardinal .tri) r = ["tṛtīya"] := rfl
  simp [nextMember, h, Count.value]

-- coverage: 5.2.56 | optional_tama | Exact range of bare ḍaṭ alongside tamaṭ after applying the two mandatory overrides in this inventory
theorem optional_tama (n : Count) (r : Register) :
    plans (.cardinal n) r = [.bareDat, .onDat .tamat] ↔
      20 ≤ n.value ∧ n.value < 100 ∧ (n.value < 60 ∨ n.numeralInitial = true) := by
  cases n
  case tens e d => cases e <;> cases d <;> cases r <;> decide
  all_goals cases r <;> decide

-- coverage: 5.2.57 | hundreds_and_periods | Mandatory tamaṭ for the represented hundreds including dviśata, sahasra and three time periods
theorem hundreds_and_periods (n : Count) (h : 100 ≤ n.value) (p : Period) (r : Register) :
    plans (.cardinal n) r = [.onDat .tamat] ∧
    plans (.period p) r = [.onDat .tamat] := by
  refine ⟨?_, rfl⟩
  cases n
  case tens e d => cases e <;> cases d <;> simp [Count.value, Decade.value] at h
  all_goals first | rfl | simp [Count.value] at h

-- coverage: 5.2.58 | sixty_boundary | From sixty to below a hundred the absence of a numeral first member forces tamaṭ, with eka retaining both options
theorem sixty_boundary (n : Count) (lo : 60 ≤ n.value) (hi : n.value < 100)
    (r : Register) :
    plans (.cardinal n) r =
      if n.numeralInitial then [.bareDat, .onDat .tamat] else [.onDat .tamat] := by
  cases n
  case tens e d =>
    cases e <;> cases d <;> first | rfl | simp [Count.value, Decade.value] at lo
  all_goals simp [Count.value] at lo hi

theorem tama_examples :
    forms (.cardinal (.tens false .twenty)) .common = ["viṃśa", "viṃśatitama"] ∧
    forms (.cardinal (.tens true .thirty)) .common = ["ekatriṃśa", "ekatriṃśattama"] ∧
    forms (.cardinal (.tens false .sixty)) .common = ["ṣaṣṭitama"] ∧
    forms (.cardinal (.tens true .sixty)) .common = ["ekaṣaṣṭa", "ekaṣaṣṭitama"] ∧
    forms (.cardinal .dvisata) .common = ["dviśatatama"] ∧
    forms (.period .ardhamasa) .common = ["ardhamāsatama"] := by decide

/-! ## 59. A hymn or chant containing a cited expression

Following the Kāśikā, a quoted sequence may contain more than one word.
Here tokens are already normalized, with no intervening sandhi or accents.
This addresses the containment reading alone and selects cha before any
subsequent phonology or narrower rules outside the batch. -/

inductive Genre where
  | sukta | saman | other
  deriving DecidableEq, Repr

def occurs (phrase : List String) : List String → Bool
  | [] => phrase.isEmpty
  | x :: xs => phrase.isPrefixOf (x :: xs) || occurs phrase xs

theorem occurs_iff (phrase body : List String) :
    occurs phrase body = true ↔ phrase <:+: body := by
  induction body with
  | nil => simp [occurs]
  | cons x xs ih => simp [occurs, ih, List.infix_cons_iff]

def passageName (g : Genre) (phrase body : List String) : Option Affix :=
  if (g = .sukta ∨ g = .saman) ∧ phrase ≠ [] ∧ occurs phrase body then some .cha
  else none

-- coverage: 5.2.59 | cha_iff | Cha on a nonempty quotation precisely when the modeled sūkta or sāman contains its contiguous words
theorem cha_iff (g : Genre) (phrase body : List String) :
    passageName g phrase body = some .cha ↔
      (g = .sukta ∨ g = .saman) ∧ phrase ≠ [] ∧
      ∃ before after, before ++ phrase ++ after = body := by
  simp [passageName, occurs_iff, List.IsInfix]

theorem quotation_controls :
    passageName .sukta ["asya", "vāmasya"] ["x", "asya", "vāmasya", "y"] = some .cha ∧
    passageName .sukta ["asya", "vāmasya"] ["asya", "x", "vāmasya"] = none ∧
    passageName .other ["asya"] ["asya"] = none ∧
    passageName .saman [] ["asya"] = none := by decide

end Panini.Batch.B104
