import Std

/-!
# Local kṛt selection for 3.2.12–31

The sūtra text is from rows 781–800 of the pinned ashtadhyayi-com data.
The main source for the inherited conditions and examples is the Kāśikāvṛtti
on 3.2.12–31, including its quoted vārttikas. Compare Siddhāntakaumudī
2926–2946, especially the distinction between ādāya and an object, and the
two operations in 3.2.26.

* https://sa.wikisource.org/wiki/काशिका/तृतीयोऽध्यायः_/द्वितीयः_पादः
* https://sa.wikisource.org/wiki/सिद्धान्तकौमुदी/प्रकरण‌६१-७१
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.2.21.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.2.27.htm

Inputs are analysed upapadas in IAST, with an independently supplied role,
agent class and reading. The domain is otherwise eligible stems with one
upapada. There is no parser or general resolution of competing derivations.
`none` means no result in this fragment. The aṇ default of 3.2.1 appears
only in the contrasts for kṛ, pūrva + sṛ, and dṛti/nātha + hṛ.
The model omits further lexical supplements, inflection and accent.
-/

namespace Panini.Batch.B040

/-- Romanized constructors including śī, sṛ, kṛ, hṛ, bhṛ, rakṣ, dhmā and dheṭ. -/
inductive Root where
  | arh | ram | jap | shi | car | sr | kr | hr | grah | bhr
  | van | san | raksh | math | ej | dhma | dhet | ruj | vah | bhu | vad
  deriving DecidableEq

/-- Keep ac, ṭa, in, khaś and aṇ distinct even where their exponents coincide. -/
inductive Affix where
  | ac | ta | inAff | khas | an
  deriving DecidableEq

inductive Role where
  | object | locus | agent | adjunct
  deriving DecidableEq

inductive Agent where
  | elephant | informer | rice | calf | otherAnimal | other
  deriving DecidableEq

def Agent.animal : Agent → Bool
  | .elephant | .calf | .otherAnimal => true
  | _ => false

inductive Reading where
  | ordinary | cause | habit | compliance
  deriving DecidableEq

/-- The causative here is unprefixed. The ud form here is noncausative. -/
inductive Base where
  | simple | causative | ud | otherPrefix
  deriving DecidableEq

structure Context where
  role : Role := .object
  agent : Agent := .other
  reading : Reading := .ordinary
  forWages : Bool := false
  designation : Bool := false
  vedic : Bool := false
  base : Base := .simple

/-- The ṭa objects of 3.2.21, taking only the three numeral examples.
The locative divā has a separate branch. -/
def extraObjects : List String :=
  ["vibhā", "niśā", "prabhā", "bhās", "kāra", "anta", "ananta", "ādi",
   "nāndī", "lipi", "libi", "bali", "bhakti", "kartṛ", "citra", "kṣetra",
   "eka", "dvi", "tri", "jaṅghā", "bāhu", "ahar", "dhanus", "arus"]

def prohibited : List String :=
  ["śabda", "śloka", "kalaha", "gāthā", "vaira", "cāṭu", "sūtra", "mantra", "pada"]

/-- Follow the Nyāsa on 3.2.21 for the vārttika about these four words.
It reads ac in ordinary usage and retains ṭa in the senses of 3.2.20. -/
def acObjects : List String := ["kim", "yad", "tad", "bahu"]

def ordinaryMake (w : String) (c : Context) : Affix :=
  if w ∈ prohibited then .an
  else if c.reading ≠ .ordinary ∨ w ∈ extraObjects ∨ (c.forWages ∧ w = "karman") then .ta
  else if w ∈ acObjects then .ac
  else .an

/-- Local competition of 3.2.20–24 after the designation case of 3.2.14.
The agent restrictions here and in the ram/jap branches follow the vārttikas. -/
def make (w : String) (c : Context) : Option Affix :=
  if c.role = .locus ∧ w = "divā" then some .ta
  else if c.role = .object then
    if (c.agent = .rice ∧ w = "stamba") ∨ (c.agent = .calf ∧ w = "śakṛt") then
      some .inAff
    else some (ordinaryMake w c)
  else none

def license (a : Affix) (p : Prop) [Decidable p] : Option Affix :=
  if p then some a else none

@[simp] theorem license_iff (a : Affix) (p : Prop) [Decidable p] :
    license a p = some a ↔ p := by
  by_cases h : p <;> simp [license, h]

/-- Selection on a simple root outside the śam designation case.
For 3.2.17 the modeled uses are two objects and the absolutive ādāya.
For 3.2.18 we take the adverbial readings. -/
def simple (r : Root) (w : String) (c : Context) : Option Affix :=
  match r with
  | .arh => license .ac (c.role = .object)
  | .ram => license .ac (c.role = .locus ∧ w = "stamba" ∧ c.agent = .elephant)
  | .jap => license .ac (c.role = .locus ∧ w = "karṇa" ∧ c.agent = .informer)
  | .shi => license .ac (c.role = .locus)
  | .car => license .ta (c.role = .locus ∨
      (c.role = .object ∧ w ∈ ["bhikṣā", "senā"]) ∨
      (c.role = .adjunct ∧ w = "ādāya"))
  | .sr =>
      if c.role = .object ∧ w = "pūrva" then some .an
      else license .ta ((c.role = .adjunct ∧ w ∈ ["puras", "agratas", "agre"]) ∨
        (c.role = .agent ∧ w = "pūrva"))
  | .kr => make w c
  | .hr =>
      if c.role = .object ∧ w ∈ ["dṛti", "nātha"] then
        some (if c.agent.animal then .inAff else .an)
      else none
  | .grah => license .inAff (c.role = .object ∧ w = "phala")
  | .bhr => license .inAff (c.role = .object ∧ w = "ātman")
  | .van | .san | .raksh | .math => license .inAff (c.vedic ∧ c.role = .object)
  | .dhma | .dhet =>
      license .khas (c.role = .object ∧
        (w = "nāsikā" ∨ (w = "stana" ∧ r = .dhet) ∨ w ∈ ["nāḍī", "muṣṭi"]))
  | _ => none

def select (r : Root) (w : String) (c : Context := {}) : Option Affix :=
  match c.base with
  | .simple =>
      if c.designation ∧ w = "śam" then some .ac
      else simple r w c
  | .causative => license .khas (c.role = .object ∧ r = .ej)
  | .ud => license .khas (c.role = .object ∧ w = "kūla" ∧ (r = .ruj ∨ r = .vah))
  | .otherPrefix => none

/-! ## ac and ṭa with unprefixed roots -/

-- coverage: 3.2.12 | arh_object | For simple arh without naming, ac requires an object upapada and suffices for every such input.
theorem arh_object (w : String) (p : Role) :
    select .arh w { role := p } = some .ac ↔ p = .object := by
  simp [select, simple]

-- coverage: 3.2.13 | ordered_locatives | The two locative readings require the respective word and the elephant or informer referent.
theorem ordered_locatives (w : String) (a : Agent) (p : Role) :
    (select .ram w { role := p, agent := a } = some .ac ↔
      p = .locus ∧ w = "stamba" ∧ a = .elephant) ∧
    (select .jap w { role := p, agent := a } = some .ac ↔
      p = .locus ∧ w = "karṇa" ∧ a = .informer) := by
  simp [select, simple]

-- coverage: 3.2.14 | naming_priority | On simple roots, śam in naming gives ac even against the habitual kṛ rule.
theorem naming_priority (r : Root) (c : Context) :
    select r "śam" { c with base := .simple, designation := true } = some .ac ∧
    select .kr "śam" { reading := .habit } = some .ta := by
  constructor
  · rfl
  · decide

-- coverage: 3.2.15 | sleep_locus | Simple śī has ac for the ordinary locus reading, excluding supplementary uses.
theorem sleep_locus (w : String) (p : Role) :
    select .shi w { role := p } = some .ac ↔ p = .locus := by
  simp [select, simple]

-- coverage: 3.2.16 | shared_locus | The same locative role licenses ṭa for car and ac for śī.
theorem shared_locus (w : String) :
    select .car w { role := .locus } = some .ta ∧
    select .shi w { role := .locus } = some .ac := by
  simp [select, simple]

-- coverage: 3.2.17 | car_extensions | Outside locatives the object uses of bhikṣā and senā and the absolutive ādāya license ṭa.
theorem car_extensions (w : String) :
    (select .car w = some .ta ↔ w = "bhikṣā" ∨ w = "senā") ∧
    (select .car w { role := .adjunct } = some .ta ↔ w = "ādāya") := by
  simp [select, simple]

-- coverage: 3.2.18 | sr_adverbs | Adverbial upapadas of simple sṛ select ṭa for puras, agratas and agre in this fragment.
theorem sr_adverbs (w : String) :
    select .sr w { role := .adjunct } = some .ta ↔
      w = "puras" ∨ w = "agratas" ∨ w = "agre" := by
  simp [select, simple]

-- coverage: 3.2.19 | purva_role | Agentive pūrva licenses ṭa and the object reading instead keeps the aṇ fallback.
theorem purva_role (p : Role) :
    (select .sr "pūrva" { role := p } = some .ta ↔ p = .agent) ∧
    (select .sr "pūrva" { role := p } = some .an ↔ p = .object) := by
  cases p <;> decide

/-! ## Competition for kṛ -/

-- coverage: 3.2.20 | kr_readings | For ordinary unlisted objects of kṛ, cause, habit and compliance are precisely the ṭa readings.
theorem kr_readings (w : String) (s : Reading)
    (hb : w ∉ prohibited) (he : w ∉ extraObjects) :
    select .kr w { reading := s } = some .ta ↔
      s = .cause ∨ s = .habit ∨ s = .compliance := by
  by_cases ha : w ∈ acObjects <;> cases s <;> simp [select, simple, make, ordinaryMake, hb, he, ha]

private theorem lists_separate : ∀ w ∈ prohibited, w ∉ extraObjects := by
  decide

-- coverage: 3.2.21 | kr_extensions | In ordinary unpaid readings, distinguish locative divā from the modeled object list including eka, dvi and tri.
theorem kr_extensions (w : String) :
    (select .kr w = some .ta ↔ w ∈ extraObjects) ∧
    (select .kr w { role := .locus } = some .ta ↔ w = "divā") := by
  by_cases h : w ∈ prohibited
  · simp [select, simple, make, ordinaryMake, h, lists_separate w h]
  · by_cases ha : w ∈ acObjects <;> simp [select, simple, make, ordinaryMake, h, ha]

theorem ac_reading (w : String) (h : w ∈ acObjects) (s : Reading) :
    select .kr w { reading := s } = some (if s = .ordinary then .ac else .ta) := by
  have sep : ∀ x ∈ acObjects, x ∉ prohibited ∧ x ∉ extraObjects := by decide
  obtain ⟨hb, he⟩ := sep w h
  cases s <;> simp [select, simple, make, ordinaryMake, hb, he, h]

-- coverage: 3.2.22 | hired_work | Ordinary karman as object selects ṭa for wages and aṇ otherwise, with no wage extension to kumbha.
theorem hired_work (paid : Bool) :
    select .kr "karman" { forWages := paid } = some (if paid then .ta else .an) ∧
    select .kr "kumbha" { forWages := paid } = some .an := by
  cases paid <;> decide

-- coverage: 3.2.23 | blocked_make | All nine prohibited objects keep aṇ under every reading of 3.2.20.
theorem blocked_make (w : String) (h : w ∈ prohibited) (s : Reading) :
    select .kr w { reading := s } = some .an := by
  simp [select, simple, make, ordinaryMake, h]

private theorem ordinary_ne_in (w : String) (c : Context) :
    ordinaryMake w c ≠ .inAff := by
  unfold ordinaryMake
  split
  · decide
  · split
    · decide
    · split <;> decide

-- coverage: 3.2.24 | rice_and_calf | The in exception for kṛ pairs stamba with rice and śakṛt with a calf in object position.
theorem rice_and_calf (w : String) (a : Agent) (p : Role) :
    select .kr w { role := p, agent := a } = some .inAff ↔
      p = .object ∧ ((a = .rice ∧ w = "stamba") ∨ (a = .calf ∧ w = "śakṛt")) := by
  by_cases hp : p = .object
  · subst p
    by_cases h : (a = .rice ∧ w = "stamba") ∨ (a = .calf ∧ w = "śakṛt") <;>
      simp [select, simple, make, h, ordinary_ne_in]
  · simp [select, simple, make, hp] <;> split <;> simp

example : select .kr "stamba" { agent := .calf } = some .an ∧
    select .kr "śakṛt" { agent := .rice } = some .an := by decide

/-! ## The in and khaś groups

The example renderer below is deliberately partial. For the cases it handles,
it supplies root allomorphs and models only the needed first-member changes.
In particular, khaś takes a shortened final ā or ī and a nasal here, with n
before a dental and m before a vowel. See Siddhāntakaumudī 2942–2946.
The derivation of those allomorphs and general sandhi are outside the model.
-/

def Affix.vowel : Affix → String
  | .inAff => "i"
  | _ => "a"

def shorten (w : String) : String :=
  match w.toList.reverse with
  | 'ā' :: xs => String.mk ('a' :: xs).reverse
  | 'ī' :: xs => String.mk ('i' :: xs).reverse
  | _ => w

/-- These operations apply only after selection. For ātman, the input
is the lexical stem and the output first member is ātma plus m. -/
private def segments (r : Root) (w : String) (a : Affix) : Option (String × String) :=
  match r, a with
  | .ram, .ac | .jap, .ac =>
      if w = "śam" then none
      else some (w.dropRight 1 ++ "e", if r = .ram then "ram" else "jap")
  | .sr, .ta | .sr, .an =>
      if w = "pūrva" then some (w, if a = .ta then "sar" else "sār") else none
  | .kr, .inAff => some (w, "kar")
  | .kr, .ta | .kr, .ac | .kr, .an =>
      if w ∈ ["karman", "kumbha", "śabda", "śam", "citra"] then
        let fst := if w = "karman" then w.dropRight 1 else if w = "śam" then "śaṅ" else w
        some (fst, if a = .an then "kār" else "kar")
      else none
  | .hr, .inAff | .hr, .an => some (w, if a = .inAff then "har" else "hār")
  | .grah, .inAff => some (w.dropRight 1 ++ "e", "grah")
  | .bhr, .inAff => some (w.dropRight 1 ++ "m", "bhar")
  | .ej, .khas =>
      if w ∈ ["jana", "aṅga"] then some (shorten w ++ "m", "ejay") else none
  | .dhma, .khas | .dhet, .khas =>
      some (shorten w ++ "n", if r = .dhma then "dham" else "dhay")
  | .ruj, .khas | .vah, .khas =>
      some (shorten w ++ "m", "ud" ++ (if r = .ruj then "ruj" else "vah"))
  | _, _ => none

def stem (r : Root) (w : String) (c : Context := {}) : Option String := do
  let a ← select r w c
  let (first, second) ← segments r w a
  return first ++ second ++ a.vowel

theorem stem_needs_selection (r : Root) (w : String) (c : Context)
    (h : select r w c = none) : stem r w c = none := by
  simp [stem, h]

example : stem .ram "stamba" { role := .locus, agent := .elephant } = some "stamberama" ∧
    stem .jap "karṇa" { role := .locus, agent := .informer } = some "karṇejapa" ∧
    stem .jap "stamba" { role := .locus, agent := .informer } = none := by decide

example : stem .sr "pūrva" { role := .agent } = some "pūrvasara" ∧
    stem .sr "pūrva" = some "pūrvasāra" ∧
    stem .kr "karman" { forWages := true } = some "karmakara" ∧
    stem .kr "karman" = some "karmakāra" ∧
    stem .kr "śabda" { reading := .habit } = some "śabdakāra" := by decide

-- coverage: 3.2.25 | animal_carrier | In the carrying sense of hṛ with dṛti or nātha as object, in distinguishes animal agents from the aṇ fallback.
theorem animal_carrier (w : String) (hw : w ∈ ["dṛti", "nātha"]) (a : Agent) :
    (select .hr w { agent := a } = some .inAff ↔ a.animal = true) ∧
    (select .hr w { agent := a } = some .an ↔ a.animal = false) ∧
    select .hr w { role := .locus, agent := a } = none := by
  cases ha : a.animal <;> simp [select, simple, hw, ha]

-- coverage: 3.2.26 | fixed_forms | Generate both stipulated in stems with first-member e or m and reject the crossed object-root pairs.
theorem fixed_forms :
    stem .grah "phala" = some "phalegrahi" ∧
    stem .bhr "ātman" = some "ātmambhari" ∧
    select .grah "ātman" = none ∧ select .bhr "phala" = none := by decide

-- coverage: 3.2.27 | vedic_in | For van, san, rakṣ and math the modeled in prescription requires both Vedic register and an object.
theorem vedic_in (r : Root) (hr : r ∈ [Root.van, .san, .raksh, .math])
    (w : String) (v : Bool) (p : Role) :
    select r w { role := p, vedic := v } = some .inAff ↔ v = true ∧ p = .object := by
  simp at hr
  rcases hr with rfl | rfl | rfl | rfl <;> simp [select, simple]

-- coverage: 3.2.28 | causative_ej | Khaś with ej requires a causative stem and an object upapada in the modeled bases.
theorem causative_ej (w : String) (b : Base) (p : Role) :
    select .ej w { base := b, role := p } = some .khas ↔
      b = .causative ∧ p = .object := by
  cases b <;> simp [select, simple, license]

-- coverage: 3.2.29 | asymmetric_khas | Nāsikā licenses dhmā and dheṭ while stana licenses only dheṭ, all as objects.
theorem asymmetric_khas (p : Role) :
    (select .dhma "nāsikā" { role := p } = some .khas ↔ p = .object) ∧
    (select .dhet "nāsikā" { role := p } = some .khas ↔ p = .object) ∧
    (select .dhet "stana" { role := p } = some .khas ↔ p = .object) ∧
    select .dhma "stana" { role := p } = none := by
  cases p <;> decide

-- coverage: 3.2.30 | full_pairing | Both nāḍī and muṣṭi combine with each of dhmā and dheṭ as objects.
theorem full_pairing (r : Root) (hr : r ∈ [Root.dhma, .dhet])
    (w : String) (hw : w ∈ ["nāḍī", "muṣṭi"]) (p : Role) :
    select r w { role := p } = some .khas ↔ p = .object := by
  simp at hr
  rcases hr with rfl | rfl <;> simp [select, simple, hw]

-- coverage: 3.2.31 | ud_kula | For ruj or vah, khaś requires ud on the root and kūla as object, with all three conditions necessary.
theorem ud_kula (r : Root) (hr : r ∈ [Root.ruj, .vah]) (w : String) (b : Base) (p : Role) :
    select r w { base := b, role := p } = some .khas ↔
      b = .ud ∧ p = .object ∧ w = "kūla" := by
  simp at hr
  rcases hr with rfl | rfl <;> cases b <;> simp [select, simple, license]

example : stem .ej "jana" { base := .causative } = some "janamejaya" ∧
    stem .dhet "stana" = some "stanandhaya" ∧
    stem .dhma "nāsikā" = some "nāsikandhama" ∧
    stem .dhet "nāḍī" = some "nāḍindhaya" ∧
    stem .dhma "muṣṭi" = some "muṣṭindhama" ∧
    stem .ruj "kūla" { base := .ud } = some "kūlamudruja" ∧
    stem .vah "kūla" { base := .ud } = some "kūlamudvaha" := by decide

/-- A shared invariant across the last eight rules, independent of designation,
register, agent, reading and base. -/
theorem object_needed (r : Root) (w : String) (c : Context) (h : c.role ≠ .object) :
    select r w c ≠ some .inAff ∧ select r w c ≠ some .khas := by
  cases hb : c.base with
  | simple =>
    by_cases hn : c.designation ∧ w = "śam"
    · simp [select, hb, hn]
    · cases r <;> simp [select, hb, hn, simple, make, h, license] <;> split <;> simp
  | _ => simp [select, hb, h, license]

end Panini.Batch.B040
