import Std

/-!
# Aṣṭādhyāyī 4.4.100–119 • derivatives from locative constructions

Inputs are uninflected IAST bases in already interpreted, conventional
designations (saṃjñā). The locative relation from 4.4.98 is presupposed.
The output preserves the technical affix even when its audible exponent
coincides with another's. An empty list means no analysis in this fragment.
In particular 4.4.98 itself and the competing formations of 4.3.53 are
outside it. Both gaṇas in 102–103 are sampled. The two normalized inputs
samānodara and sodara presuppose the optional shortening in 6.3.88.
The model stops before gender and case endings. Accent annotations cover
selected contrasts only. List order expresses no preference.

Sources in the numbering of ashtadhyayi-com/data revision
1ad4bfdf66bf73763e4be689d37382e46288bfe4, particularly its expanded readings:
* Kāśikāvṛtti and Nyāsa ad 4.4.100–119, Sanskrit Documents, e.g.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.101.htm
  (yogavibhāga permitting ṇa too) and
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.103.htm
  (includes 104). The commentary headings distinguish some page numbers.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.107.htm
  (tīrtha as teacher), and the following pages through 110 for the
  changes of sense and the two distinct scopes of bhave and chandasi.
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.113.htm
  and https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.117.htm
  for optionality, affix carryover and accent. For 117 the gha + cha
  analysis follows the Nyāsa and the pinned segmentation.
* Worked derivations at https://akshara.ru/sutraani/4/4/104 and
  https://sanskritvidya.com/panini/4/4/111 and
  https://sanskritvidya.com/hi/panini/4/4/119.
  The Nyāsa's accent contrast on agra is kept local. No accent is
  inferred for 118 from 117 (compare the Vedic examples in
  https://sanskritvidya.com/hi/panini/4/4/118).
-/

namespace Panini.Batch.B093

inductive Register where
  | ordinary | vedic
  deriving DecidableEq, Repr

inductive Tirtha where
  | teacher | ford
  deriving DecidableEq, Repr

inductive Sense where
  | suitable
  | resident (reading : Tirtha)
  | hasLain
  | occurring
  | given
  deriving DecidableEq, Repr

inductive Affix where
  | «ṇa» | «ṇya» | «ṭhak» | «ṭhañ» | «ḍhañ» | ya | «ḍha» | yat
  | «ḍyaṇ» | «aṇ» | «ḍyat» | «ḍya» | yan | ghan | gha | cha
  deriving DecidableEq, Repr

inductive Accent where
  | unspecified | initialHigh | finalHigh | finalSvarita | highOnO
  deriving DecidableEq, Repr

structure Form where
  affix : Affix
  stem : String
  accent : Accent
  deriving DecidableEq, Repr

/-- The sādhu exceptions selected in 100–106. The two sabhā rules
share their base and sense, so register decides between them. -/
def suitable (r : Register) (b : String) : List Affix :=
  if b = "bhakta" then [.«ṇa»]
  else if b = "pariṣad" then [.«ṇya», .«ṇa»]
  else if b ∈ ["kathā", "vikathā"] then [.«ṭhak»]
  else if b ∈ ["guḍa", "kulmāṣa", "saktu"] then [.«ṭhañ»]
  else if b ∈ ["pathin", "atithi", "vasati", "svapati"] then [.«ḍhañ»]
  else if b = "sabhā" then [if r = .vedic then .«ḍha» else .ya]
  else []

/-- Single-affix bhava cases. The general yat of 110 is sampled by
megha and vidyut from the Vedic passage quoted in the Kāśikā. -/
def singleBhava (b : String) : Option Affix :=
  if b ∈ ["pāthas", "nadī"] then some .«ḍyaṇ»
  else if b ∈ ["veśanta", "himavat"] then some .«aṇ»
  else if b ∈ ["sagarbha", "sayūtha", "sanuta"] then some .yan
  else if b = "tugra" then some .ghan
  else if b ∈ ["samudra", "abhra"] then some .gha
  else if b ∈ ["megha", "vidyut"] then some .yat
  else none

/-- An explicit yat remains alongside the special alternatives in 113
and 116–117. In 117 ca also brings forward ghan from 115. -/
def bhava (b : String) : List Affix :=
  if b = "srotas" then [.yat, .«ḍyat», .«ḍya»]
  else if b = "agra" then [.yat, .gha, .cha, .ghan]
  else (singleBhava b).toList

def choices (r : Register) (s : Sense) (b : String) : List Affix :=
  match s with
  | .suitable => suitable r b
  | .resident .teacher => if b = "samānatīrtha" then [.yat] else []
  | .resident .ford => []
  | .hasLain =>
    if b = "samānodara" then [.yat] else if b = "sodara" then [.ya] else []
  | .occurring => if r = .vedic then bhava b else []
  | .given => if r = .vedic ∧ b = "barhis" then [.yat] else []

/-! ## Stem operations on the vowels and endings in this sample

The first-vowel grade, ṭi deletion and final-vowel deletion are the
local effects of 7.2.117, 6.4.143–144 and 6.4.148 respectively. We use
only the environments encountered here. The spelling adjustments for
samānatīrtha and barhis are local applications of 6.3.87 and 8.3.59.
-/

private def strengthen : List Char → List Char
  | [] => []
  | c :: cs =>
    if c ∈ ['a', 'ā'] then 'ā' :: cs
    else if c ∈ ['i', 'ī', 'e'] then 'a' :: 'i' :: cs
    else if c ∈ ['u', 'ū', 'o'] then 'a' :: 'u' :: cs
    else c :: strengthen cs

private def takesVrddhi : Affix → Bool
  | .«ṇa» | .«ṇya» | .«ṭhak» | .«ṭhañ» | .«ḍhañ» | .«ḍyaṇ» | .«aṇ» => true
  | _ => false

private def cutTi : List Char → List Char
  | [] => []
  | c :: cs => if c ∈ ['a', 'ā', 'i', 'ī', 'u', 'ū', 'e', 'o'] then cs else cutTi cs

/-- Work right to left for ṭi. The only n-final base taking ḍhañ here is pathin. -/
private def trimBase (a : Affix) (xs : List Char) : List Char :=
  let rev := xs.reverse
  if a ∈ [.«ḍyaṇ», .«ḍyat», .«ḍya»] ∨ (a = .«ḍhañ» ∧ rev.head? = some 'n') then
    (cutTi rev).reverse
  else match rev with
    | [] => []
    | c :: cs => if c ∈ ['a', 'ā', 'i', 'ī'] then cs.reverse else xs

private def exponent (a : Affix) (b : String) : String :=
  match a with
  | .«ṇa» | .«aṇ» => "a"
  | .«ṭhak» | .«ṭhañ» => if b.toList.reverse.head? = some 'u' then "ka" else "ika"
  | .«ḍhañ» | .«ḍha» => "eya"
  | .ghan | .gha => "iya"
  | .cha => "īya"
  | _ => "ya"

private def accent (a : Affix) (b : String) : Accent :=
  match a with
  | .yat => if b = "samānodara" then .highOnO else .unspecified
  | .«ḍyat» => .finalSvarita
  | .ya | .«ḍya» => .finalHigh
  | .gha => if b = "agra" then .finalHigh else .unspecified
  | .yan | .ghan => .initialHigh
  | _ => .unspecified

def realize (b : String) (a : Affix) : Form :=
  let base := if b = "samānatīrtha" then "satīrtha" else if b = "barhis" then "barhiṣ" else b
  let graded := if takesVrddhi a then strengthen base.toList else base.toList
  ⟨a, String.mk (trimBase a graded) ++ exponent a b, accent a b⟩

def derive (r : Register) (s : Sense) (b : String) : List Form :=
  (choices r s b).map (realize b)

/-- Exact correspondence between an output and its recoverable affix.
Coinciding spellings cannot introduce a spurious affix analysis. -/
theorem mem_derive_iff (r : Register) (s : Sense) (b : String) (f : Form) :
    f ∈ derive r s b ↔ f.affix ∈ choices r s b ∧ f = realize b f.affix := by
  rw [derive, List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨ha, rfl⟩
  · rintro ⟨ha, h⟩
    exact ⟨f.affix, ha, h.symm⟩

/-- The Vedic restriction outlasts the bhava sense in 119. -/
theorem vedic_scope (b : String) :
    derive .ordinary .occurring b = [] ∧ derive .ordinary .given b = [] := by
  simp [derive, choices]

/-- The new sense has exactly one domain here, even allowing arbitrary
strings. It still depends on register. -/
theorem given_iff (r : Register) (b : String) :
    derive r .given b ≠ [] ↔ r = .vedic ∧ b = "barhis" := by
  by_cases h : r = .vedic ∧ b = "barhis" <;> simp [derive, choices, h]

/-- Across all string inputs, precisely two Vedic bhava bases have
distinct analyses which become identical upon erasing accent and affix. -/
theorem homographs_iff (b : String) :
    ¬ ((derive .vedic .occurring b).map Form.stem).Nodup ↔
      b = "srotas" ∨ b = "agra" := by
  by_cases hs : b = "srotas"
  · subst b
    decide
  by_cases ha : b = "agra"
  · subst b
    decide
  simp only [derive, choices, if_pos rfl, bhava, if_neg hs, if_neg ha]
  cases singleBhava b <;> simp [hs, ha]

/-- Keeping just the spelling and the partial accent information
already distinguishes every bhava alternative for each base. -/
theorem accented_unique (b : String) :
    ((derive .vedic .occurring b).map (fun f => (f.stem, f.accent))).Nodup := by
  by_cases hs : b = "srotas"
  · subst b
    decide
  by_cases ha : b = "agra"
  · subst b
    decide
  simp only [derive, choices, if_pos rfl, bhava, if_neg hs, if_neg ha]
  cases singleBhava b <;> simp

/-! ## Derivations and scope checks -/

-- coverage: 4.4.100 | bhakta_grade | Cooked rice in the suitability construction gives bhākta with ṇa.
theorem bhakta_grade (r : Register) :
    derive r .suitable "bhakta" = [⟨.«ṇa», "bhākta", .unspecified⟩] := by
  cases r <;> decide

-- coverage: 4.4.101 | parisad_pair | Pariṣad with ṇya and the additional ṇa under the Kāśikā's divided reading.
theorem parisad_pair :
    derive .ordinary .suitable "pariṣad" =
      [⟨.«ṇya», "pāriṣadya", .unspecified⟩, ⟨.«ṇa», "pāriṣada", .unspecified⟩] := by decide

-- coverage: 4.4.102 | katha_sample | Two kathādi members with ṭhak, first-vowel grade and final ā deletion.
theorem katha_sample :
    derive .ordinary .suitable "kathā" = [⟨.«ṭhak», "kāthika", .unspecified⟩] ∧
    derive .ordinary .suitable "vikathā" = [⟨.«ṭhak», "vaikathika", .unspecified⟩] := by decide

-- coverage: 4.4.103 | guda_sample | Three guḍādi members with ṭhañ including the u-final ka variant.
theorem guda_sample :
    derive .ordinary .suitable "guḍa" = [⟨.«ṭhañ», "gauḍika", .unspecified⟩] ∧
    derive .ordinary .suitable "kulmāṣa" = [⟨.«ṭhañ», "kaulmāṣika", .unspecified⟩] ∧
    derive .ordinary .suitable "saktu" = [⟨.«ṭhañ», "sāktuka", .unspecified⟩] := by decide

-- coverage: 4.4.104 | pathin_group | Four suitability bases with ḍhañ including loss of final in in pathin.
theorem pathin_group :
    ["pathin", "atithi", "vasati", "svapati"].map (derive .ordinary .suitable) =
      ["pātheya", "ātitheya", "vāsateya", "svāpateya"].map
        (fun x => [Form.mk .«ḍhañ» x .unspecified]) := by decide

-- coverage: 4.4.105 | ordinary_assembly | Ordinary sabhā gives sabhya with ya and final high accent.
theorem ordinary_assembly :
    derive .ordinary .suitable "sabhā" = [⟨.ya, "sabhya", .finalHigh⟩] := by decide

-- coverage: 4.4.106 | vedic_assembly | Vedic ḍha replaces ordinary ya for sabhā in the same sense.
theorem vedic_assembly :
    derive .vedic .suitable "sabhā" = [⟨.«ḍha», "sabheya", .unspecified⟩] ∧
    .ya ∉ choices .vedic .suitable "sabhā" := by decide

-- coverage: 4.4.107 | fellow_student | Resident with the same teacher yields satīrthya, excluding the ford reading.
theorem fellow_student (r : Register) :
    derive r (.resident .teacher) "samānatīrtha" = [⟨.yat, "satīrthya", .unspecified⟩] ∧
    derive r (.resident .ford) "samānatīrtha" = [] := by
  cases r <;> decide

-- coverage: 4.4.108 | full_womb | For the unshortened same-womb base, yat with udātta on o.
theorem full_womb (r : Register) :
    derive r .hasLain "samānodara" = [⟨.yat, "samānodarya", .highOnO⟩] := by
  cases r <;> decide

-- coverage: 4.4.109 | short_womb | After prior shortening to sodara, ya bears final accent and yat is displaced.
theorem short_womb (r : Register) :
    derive r .hasLain "sodara" = [⟨.ya, "sodarya", .finalHigh⟩] ∧
    .yat ∉ choices r .hasLain "sodara" := by
  cases r <;> decide

-- coverage: 4.4.110 | vedic_occurrence | Vedic yat on megha and vidyut in the bhava sense, with the register boundary.
theorem vedic_occurrence :
    derive .vedic .occurring "megha" = [⟨.yat, "meghya", .unspecified⟩] ∧
    derive .vedic .occurring "vidyut" = [⟨.yat, "vidyutya", .unspecified⟩] ∧
    ∀ b, derive .ordinary .occurring b = [] := by
  exact ⟨by decide, by decide, fun b => (vedic_scope b).1⟩

-- coverage: 4.4.111 | pathas_and_nadi | Vedic ḍyaṇ deletes as or ī and gives pāthya and nādya.
theorem pathas_and_nadi :
    derive .vedic .occurring "pāthas" = [⟨.«ḍyaṇ», "pāthya", .unspecified⟩] ∧
    derive .vedic .occurring "nadī" = [⟨.«ḍyaṇ», "nādya", .unspecified⟩] := by decide

-- coverage: 4.4.112 | vesanta_and_himavat | Vedic aṇ with vṛddhi for both bases before gender suffixes.
theorem vesanta_and_himavat :
    derive .vedic .occurring "veśanta" = [⟨.«aṇ», "vaiśanta", .unspecified⟩] ∧
    derive .vedic .occurring "himavat" = [⟨.«aṇ», "haimavata", .unspecified⟩] := by decide

-- coverage: 4.4.113 | srotas_options | Optional ḍyat and ḍya shorten srotas and differ in accent, alongside yat.
theorem srotas_options :
    derive .vedic .occurring "srotas" =
      [⟨.yat, "srotasya", .unspecified⟩, ⟨.«ḍyat», "srotya", .finalSvarita⟩,
       ⟨.«ḍya», "srotya", .finalHigh⟩] := by decide

-- coverage: 4.4.114 | yan_group | Initial high accent of yan on the three already shortened Vedic bases.
theorem yan_group :
    ["sagarbha", "sayūtha", "sanuta"].map (derive .vedic .occurring) =
      ["sagarbhya", "sayūthya", "sanutya"].map
        (fun x => [Form.mk .yan x .initialHigh]) := by decide

-- coverage: 4.4.115 | tugra_ghan | Vedic tugra yields tugriya with ghan instead of the default yat.
theorem tugra_ghan :
    derive .vedic .occurring "tugra" = [⟨.ghan, "tugriya", .initialHigh⟩] := by decide

-- coverage: 4.4.116 | agra_retains_yat | Explicit yat survives beside gha after agra, in contrast to abhra.
theorem agra_retains_yat :
    ⟨.yat, "agrya", .unspecified⟩ ∈ derive .vedic .occurring "agra" ∧
    .gha ∈ choices .vedic .occurring "agra" ∧
    .yat ∉ choices .vedic .occurring "abhra" := by decide

-- coverage: 4.4.117 | agra_options | Gha and cha supplement yat and carried ghan, with distinct accents on agriya.
theorem agra_options :
    derive .vedic .occurring "agra" =
      [⟨.yat, "agrya", .unspecified⟩, ⟨.gha, "agriya", .finalHigh⟩,
       ⟨.cha, "agrīya", .unspecified⟩, ⟨.ghan, "agriya", .initialHigh⟩] := by decide

-- coverage: 4.4.118 | sea_and_cloud | The two gha formations exclude the extra agra alternatives.
theorem sea_and_cloud :
    derive .vedic .occurring "samudra" = [⟨.gha, "samudriya", .unspecified⟩] ∧
    derive .vedic .occurring "abhra" = [⟨.gha, "abhriya", .unspecified⟩] := by decide

-- coverage: 4.4.119 | given_on_barhis | Vedic barhis with the new given sense yields barhiṣya, excluding abhra.
theorem given_on_barhis :
    derive .vedic .given "barhis" = [⟨.yat, "barhiṣya", .unspecified⟩] ∧
    derive .vedic .given "abhra" = [] ∧
    derive .ordinary .given "barhis" = [] := by decide

end Panini.Batch.B093
