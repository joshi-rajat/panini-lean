import Std

/-!
# Pāṇini 4.3.128–147 · belonging to a group, products and parts

Sūtras and inherited terms, rows 1701–1720 of
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt

The semantic analysis and examples follow the Kāśikāvṛtti, with the Nyāsa
and Bālamanoramā on the indicated sūtras. References use the pinned numbering,
since some headings inside the commentary pages have shifted numbers.

The input nouns are already analysed, uninflected stems in SLP1. Each character
represents one sound. For instance S is ś, z is ṣ, w is ṭ, R is ṇ, Y is ñ,
T is th, B is bh, E is ai, and O is au. Homonyms and compounds are outside the
domain. The caller supplies the intended referent, source class and initial
accent. Parameters in a proof test the effect of a feature, without asserting
that every combination occurs. The two selectors return affixes at this stage, before later exceptions
(e.g. 4.3.148–153). Empty lists mean no licence **in this model**. The lists
implement local optionality among derivatives and omit the free paraphrase.

The small unaccented spelling function is for the witnessed stem shapes below.
It omits inflection, accent assignment, optional phonological rules and special
stem alternations. Selection retains aṇ and añ as distinct even when they yield
the same segmental string.
-/

namespace Panini.Batch.B086

inductive Affix where
  | an     -- अण्
  | anj    -- अञ्
  | vun    -- वुञ्
  | nya    -- ञ्य
  | cha    -- छ
  | tlan   -- ट्लञ्
  | mayat  -- मयट्
  | kan    -- कन्
  deriving DecidableEq, Repr

def isVowel (c : Char) : Bool := "aAiIuUfFxXeEoO".toList.contains c

def strengthen : List Char → List Char
  | [] => []
  | c :: cs =>
    if "aA".toList.contains c then 'A' :: cs
    else if "iIeE".toList.contains c then 'E' :: cs
    else if "uUoO".toList.contains c then 'O' :: cs
    else if "fF".toList.contains c then 'A' :: 'r' :: cs
    else if "xX".toList.contains c then 'A' :: 'l' :: cs
    else c :: strengthen cs

/-- 4.3.133 and 138 pair a selected aṇ with a change to its base.
For the former, remove precisely the three final sounds of ika. The latter
inserts ṣ **after** u, so the u cannot become av before the suffix. -/
def prepared (s : String) (a : Affix) : List Char :=
  if a = .an ∧ s = "ATarvaRika" then s.toList.take (s.toList.length - 3)
  else if a = .an ∧ s ∈ ["trapu", "jatu"] then s.toList ++ ['z']
  else s.toList

def beforeVowel (cs : List Char) : List Char :=
  match cs.reverse with
  | 'a' :: rest | 'A' :: rest | 'i' :: rest | 'I' :: rest => rest.reverse
  | 'u' :: rest | 'U' :: rest => rest.reverse ++ ['a', 'v']
  | _ => cs

/-- Limited realization of the affixes on the cited examples. In particular
ṭlañ keeps the ī of śamī. The mayaṭ examples below use vowel-final bases. -/
def spell (s : String) (a : Affix) : String :=
  let base := prepared s a
  match a with
  | .an | .anj => String.mk (beforeVowel (strengthen base)) ++ "a"
  | .vun => String.mk (beforeVowel (strengthen base)) ++ "aka"
  | .nya => String.mk (beforeVowel (strengthen base)) ++ "ya"
  | .cha => String.mk (beforeVowel base) ++ "Iya"
  | .tlan => String.mk (strengthen base) ++ "la"
  | .mayat => String.mk base ++ "maya"
  | .kan => String.mk base ++ "ka"

/-!
## Tasya idam

The background is the gotra and caraṇa vuñ of 4.3.126. We restrict the
ordinary gotra comparison to a family and two types of pupils. The first
four bases of 129 are school terms. The commentary extends the same
dharma/āmnāya restriction to naṭa. For 131 we use two members of the gaṇa.
The Kāśikā on 145 treats dung as belonging to the cow, outside the two
material senses. We do not supply the separate yat derivation for milk.

* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.3.126.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.3.128.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.3.129.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.3.130.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.3.131.htm
  (includes 132 and 133)
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.3.145.htm
-/

inductive Referent where
  | assembly | brand | sign | dharma | recitation | family
  | staffStudent | pupil | dung | milk
  deriving DecidableEq, Repr

def schools : List String := ["Candoga", "OkTika", "yAjYika", "bahvfca", "nawa"]

def teaching : Referent → Bool
  | .dharma | .recitation => true
  | _ => false

def student : Referent → Bool
  | .staffStudent | .pupil => true
  | _ => false

/-- Dākṣi illustrates the ordinary gotra branch. Aṇ is available in
the student readings when vuñ is prohibited. -/
def gotra (s : String) (r : Referent) : List Affix :=
  if r = .family ∨ student r then
    if s ∈ ["rEvatika", "svApiSi"] then [.cha]
    else if s ∈ ["kOpiYjala", "hAstipada"] then [.an]
    else if s = "dAkzi" then (if student r then [.an] else [.vun])
    else []
  else []

def belonging (s : String) (r : Referent) : List Affix :=
  if s ∈ schools then
    if teaching r then [.nya]
    else if s = "Candoga" ∧ r = .family then [.an]
    else []
  else if s = "SAkala" then
    if r ∈ [.assembly, .brand, .sign] then [.an, .vun]
    else if teaching r then [.vun] else []
  else if s = "ATarvaRika" then
    if teaching r then [.an] else []
  else if s = "go" then
    if r = .dung then [.mayat] else []
  else gotra s r

def belongedForms (s : String) (r : Referent) : List String :=
  (belonging s r).map (spell s)

-- coverage: 4.3.128 | sakalaAlternation | Śākala gives both aṇ and vuñ in the three inherited readings, with two distinct stems
theorem sakalaAlternation (r : Referent) :
    (belongedForms "SAkala" r = ["SAkala", "SAkalaka"] ↔
      r = .assembly ∨ r = .brand ∨ r = .sign) ∧
    (belonging "SAkala" .dharma = [.vun]) := by
  cases r <;> decide

-- coverage: 4.3.129 | nyaDomain | All five bases take ñya exactly for dharma or recitation within the referent inventory
theorem nyaDomain (s : String) (hs : s ∈ schools) (r : Referent) :
    .nya ∈ belonging s r ↔ r = .dharma ∨ r = .recitation := by
  simp only [belonging, if_pos hs]
  cases r <;> simp [teaching] <;> split <;> simp

theorem schoolForms :
    schools.map (fun s => belongedForms s .recitation) =
      [["CAndogya"], ["OkTikya"], ["yAjYikya"], ["bAhvfcya"], ["nAwya"]] ∧
    belongedForms "Candoga" .family = ["CAndoga"] := by decide

-- coverage: 4.3.130 | studentProhibition | The two pupil readings exclude gotra vuñ for every input of the gotra selector, preserving the Dākṣi aṇ alternative
theorem studentProhibition (s : String) (r : Referent) (h : r = .staffStudent ∨ r = .pupil) :
    .vun ∉ gotra s r ∧ belongedForms "dAkzi" r = ["dAkza"] ∧
    belonging "dAkzi" .family = [.vun] := by
  rcases h with rfl | rfl
  all_goals
    constructor
    · simp [gotra, student]
      repeat' first | split | decide
    · decide

-- coverage: 4.3.131 | raivatikaCha | Raivatika and Svāpiśi give cha stems where ordinary gotra takes vuñ
theorem raivatikaCha :
    belonging "dAkzi" .family = [.vun] ∧
    belongedForms "rEvatika" .family = ["rEvatikIya"] ∧
    belongedForms "svApiSi" .family = ["svApiSIya"] := by decide

-- coverage: 4.3.132 | twoGotrasAn | Kaupiñjala and Hāstipada take aṇ in the same family reading, excluding both cha and vuñ
theorem twoGotrasAn (s : String) (hs : s = "kOpiYjala" ∨ s = "hAstipada") :
    belonging s .family = [.an] ∧ belongedForms s .family = [s] := by
  rcases hs with rfl | rfl <;> decide

-- coverage: 4.3.133 | atharvanikaLoss | Ātharvaṇika loses ika with aṇ for either school reading, with a control for the unaltered base
theorem atharvanikaLoss (r : Referent) :
    (belongedForms "ATarvaRika" r = ["ATarvaRa"] ↔
      r = .dharma ∨ r = .recitation) ∧
    prepared "ATarvaRika" .vun = "ATarvaRika".toList := by
  cases r <;> decide

-- coverage: 4.3.145 | cowDung | In the belonging relation go yields gomaya only for dung, excluding milk from this rule
theorem cowDung (r : Referent) :
    belongedForms "go" r = ["gomaya"] ↔ r = .dung := by
  cases r <;> decide

/-!
## Vikāra and avayava

4.3.134 requires a genitively related source and a change of state. The
extension to a component depends on the source category. We include the
animate añ of 154 as background for kapota, following the examples at 135.
The noun's initial pitch is lexical input, independent of its final sounds.
The gaṇa lists are deliberately restricted samples.

* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.3.134.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.3.135.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.3.136.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.3.137.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.3.138.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.3.139.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.3.140.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.3.141.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.3.142.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.3.154.htm
-/

inductive Kind where
  | animate | herb | tree | other
  deriving DecidableEq, Repr

inductive Pitch where
  | low | high | falling
  deriving DecidableEq, Repr

structure Source where
  stem : String
  kind : Kind
  initialPitch : Pitch
  deriving DecidableEq, Repr

inductive Sense where
  | product | part | unrelated
  deriving DecidableEq, Repr

inductive Register where
  | speech | vedic
  deriving DecidableEq, Repr

inductive Use where
  | ordinary | food | clothing
  deriving DecidableEq, Repr

structure Context where
  genitive : Bool := true
  sense : Sense := .product
  register : Register := .speech
  useAs : Use := .ordinary
  conventionalName : Bool := false
  deriving DecidableEq, Repr

def inScope (k : Kind) (c : Context) : Bool :=
  c.genitive && match c.sense with
    | .product => true
    | .part => k != .other
    | .unrelated => false

def kPenult (s : String) : Bool :=
  match s.toList.reverse with
  | _ :: 'k' :: _ => true
  | _ => false

def uFinal (s : String) : Bool :=
  match s.toList.reverse with
  | 'u' :: _ | 'U' :: _ => true
  | _ => false

def bilvaGroup : List String := ["bilva", "vrIhi", "mudga", "ikzu", "veRu"]
def palasaGroup : List String := ["palASa", "Kadira", "karIra", "SirIza"]

/-- Default aṇ, with the two independent reasons for añ. -/
def bySound (s : String) (pitch : Pitch) : Affix :=
  if uFinal s || pitch == .low then .anj else .an

/-- The 136–142 core precedes the mayaṭ overlay. For the two u-final
exceptions, the change to the base is in `prepared`. For the palāśa group
the optional rule both loosens obligatory añ and licenses previously
unavailable añ (ubhayatra vibhāṣā). -/
def core (b : Source) : List Affix :=
  if b.stem = "SamI" then [.tlan]
  else if b.stem ∈ palasaGroup then [.an, .anj]
  else if b.stem ∈ bilvaGroup ∨ kPenult b.stem ∨ b.stem ∈ ["trapu", "jatu"] then [.an]
  else if b.kind = .animate then [.anj]
  else [bySound b.stem b.initialPitch]

-- coverage: 4.3.136 | bilvaOverrides | Five sample members take core aṇ irrespective of initial pitch, including u-final ikṣu and veṇu
theorem bilvaOverrides (s : String) (h : s ∈ bilvaGroup) (k : Kind) (p : Pitch) :
    core ⟨s, k, p⟩ = [.an] := by
  have h₁ : s ≠ "SamI" ∧ s ∉ palasaGroup := by
    simp [bilvaGroup] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
  simp [core, h₁.1, h₁.2, h]

-- coverage: 4.3.137 | penultimateK | A penultimate k defeats both triggers of sound-based añ outside the two disjoint lexical branches
theorem penultimateK (b : Source) (hk : kPenult b.stem)
    (hs : b.stem ≠ "SamI") (hp : b.stem ∉ palasaGroup) :
    core b = [.an] := by simp [core, hk, hs, hp]

/-- The overlap is real. Tarku ends in u, while the k of kapittha is
initial. Before aṇ in the former the grade of u is reflected in av. -/
theorem tarkuControl :
    kPenult "tarku" ∧ ¬kPenult "kapitTa" ∧
    bySound "tarku" .high = .anj ∧
    (core ⟨"tarku", .other, .high⟩).map (spell "tarku") = ["tArkava"] := by decide

-- coverage: 4.3.139 | finalU | Final short or long u selects añ independently of pitch at the general phonological step
theorem finalU (s : String) (p : Pitch)
    (h : s.toList.reverse.head? = some 'u' ∨ s.toList.reverse.head? = some 'U') :
    bySound s p = .anj := by
  have hu : uFinal s = true := by
    unfold uFinal
    cases hrev : s.toList.reverse with
    | nil =>
      rw [hrev] at h
      simp at h
    | cons c cs =>
      rw [hrev] at h
      simp at h
      rcases h with rfl | rfl <;> rfl
  simp [bySound, hu]

-- coverage: 4.3.140 | lowInitial | For non-u endings exactly initial anudātta produces añ in the general phonological step
theorem lowInitial (s : String) (p : Pitch) (h : uFinal s = false) :
    bySound s p = .anj ↔ p = .low := by
  cases p <;> simp [bySound, h]

theorem twoRoutesToAnj :
    core ⟨"devadAru", .tree, .high⟩ = [.anj] ∧
    core ⟨"kapitTa", .tree, .low⟩ = [.anj] ∧
    spell "devadAru" .anj = "dEvadArava" ∧
    spell "kapitTa" .anj = "kApitTa" := by decide

-- coverage: 4.3.141 | bothSidesOptional | Palāśa and karīra differ in default pitch outcome but each admits both aṇ and añ
theorem bothSidesOptional :
    bySound "palASa" .low = .anj ∧ bySound "karIra" .high = .an ∧
    core ⟨"palASa", .tree, .low⟩ = [.an, .anj] ∧
    core ⟨"karIra", .tree, .high⟩ = [.an, .anj] ∧
    spell "palASa" .an = spell "palASa" .anj := by decide

/-!
## Mayaṭ and the piṣṭa exception

The optional rule in 143 can coexist with a special affix. In 144 the
vṛddha test uses the first vowel of the stem (1.1.73). The independent
single-vowel extension discussed in the commentary is omitted. Vedic
results here describe the stage before 150–151. For piṣṭa we represent
the Kāśikā's unnamed modification and the lexicalized cake name of the
Bālamanoramā. These form a separate branch from general optional mayaṭ.

* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.3.143.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.3.144.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.3.146.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.3.147.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.73.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.2.117.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.148.htm
-/

def vrddha (s : String) : Bool :=
  match s.toList.find? isVowel with
  | some 'A' | some 'E' | some 'O' => true
  | _ => false

def saraGroup : List String := ["Sara", "darBa", "tfRa", "soma"]

def generalChoices (b : Source) (c : Context) : List Affix :=
  if c.register = .speech ∧ c.useAs = .ordinary then
    if vrddha b.stem ∨ b.stem ∈ saraGroup then [.mayat]
    else .mayat :: core b
  else core b

def material (b : Source) (c : Context) : List Affix :=
  if inScope b.kind c then
    if b.stem = "pizwa" ∧ c.sense = .product then
      if c.conventionalName then [.kan] else [.mayat]
    else generalChoices b c
  else []

def forms (b : Source) (c : Context) : List String := (material b c).map (spell b.stem)

theorem coreFacts (b : Source) : core b ≠ [] ∧ .mayat ∉ core b := by
  unfold core
  repeat' first | split | simp [bySound] | decide

theorem generalNonempty (b : Source) (c : Context) : generalChoices b c ≠ [] := by
  unfold generalChoices
  split
  · split <;> simp
  · exact (coreFacts b).1

theorem materialScope (b : Source) (c : Context) :
    material b c ≠ [] ↔ inScope b.kind c = true := by
  unfold material
  split
  · rename_i h
    split
    · split <;> simp [h]
    · simp [h, generalNonempty]
  · rename_i h
    simp [h]

-- coverage: 4.3.134 | productScope | For all source classes a product requires a genitive relation, while an unrelated referent gets no material affix
theorem productScope (b : Source) (c : Context) :
    (material b { c with sense := .product } ≠ [] ↔ c.genitive = true) ∧
    material b { c with sense := .unrelated } = [] := by
  constructor
  · rw [materialScope]
    simp [inScope]
  · simp [material, inScope]

-- coverage: 4.3.135 | partScope | Genitive part derivations are available exactly for animate, herb and tree sources
theorem partScope (b : Source) (c : Context) :
    material b { c with sense := .part } ≠ [] ↔
      c.genitive = true ∧ (b.kind = .animate ∨ b.kind = .herb ∨ b.kind = .tree) := by
  rw [materialScope]
  cases h : b.kind <;> simp [inScope]

theorem stoneExample :
    material ⟨"aSman", .other, .high⟩ {} = [.mayat, .an] ∧
    material ⟨"aSman", .other, .high⟩ { genitive := false } = [] := by decide

theorem partExamples :
    forms ⟨"kapota", .animate, .high⟩ { sense := .part } = ["kapotamaya", "kApota"] ∧
    forms ⟨"mUrvA", .herb, .high⟩ { sense := .part } = ["mUrvAmaya", "mOrva"] ∧
    forms ⟨"bilva", .tree, .low⟩ { sense := .part } = ["bilvamaya", "bElva"] ∧
    forms ⟨"aSman", .other, .high⟩ { sense := .part } = [] := by decide

-- coverage: 4.3.138 | tinAndLac | Trapu and jatu override u-final añ with ṣuk plus aṇ and reject a component reading
theorem tinAndLac :
    forms ⟨"trapu", .other, .high⟩ {} = ["trapumaya", "trApuza"] ∧
    forms ⟨"jatu", .other, .high⟩ {} = ["jatumaya", "jAtuza"] ∧
    material ⟨"trapu", .other, .high⟩ { sense := .part } = [] ∧
    material ⟨"jatu", .other, .high⟩ { sense := .part } = [] ∧
    prepared "trapu" .mayat = "trapu".toList := by decide

-- coverage: 4.3.142 | samiException | Śamī has ṭlañ instead of pitch-based añ and retains ī before la for both product and part
theorem samiException :
    bySound "SamI" .low = .anj ∧ core ⟨"SamI", .tree, .low⟩ = [.tlan] ∧
    forms ⟨"SamI", .tree, .low⟩ {} = ["SamImaya", "SAmIla"] ∧
    forms ⟨"SamI", .tree, .low⟩ { sense := .part } = ["SamImaya", "SAmIla"] := by decide

-- coverage: 4.3.143 | mayatContext | Outside piṣṭa, mayaṭ is available exactly in licensed ordinary speech uses at this stage
theorem mayatContext (b : Source) (c : Context) (h : b.stem ≠ "pizwa") :
    .mayat ∈ material b c ↔ inScope b.kind c = true ∧
      c.register = .speech ∧ c.useAs = .ordinary := by
  have hn := (coreFacts b).2
  by_cases hs : inScope b.kind c = true
  · simp only [material, if_pos hs, h, false_and, if_false, true_and, generalChoices]
    split
    · rename_i hr
      split <;> simp [hr.1, hr.2, hs]
    · rename_i hr
      simp [hr, hn]
  · simp [material, hs]

theorem optionalControls :
    material ⟨"mudga", .herb, .low⟩ {} = [.mayat, .an] ∧
    material ⟨"mudga", .herb, .low⟩ { useAs := .food } = [.an] ∧
    material ⟨"mUrvA", .herb, .high⟩ { useAs := .clothing } = [.an] ∧
    material ⟨"bilva", .tree, .low⟩ { register := .vedic } = [.an] := by decide

-- coverage: 4.3.144 | compulsoryMayat | In ordinary speech a vṛddha first vowel or a sampled śarādi member makes mayaṭ the sole general choice
theorem compulsoryMayat (b : Source) :
    generalChoices b {} = [.mayat] ↔ vrddha b.stem = true ∨ b.stem ∈ saraGroup := by
  have hn := (coreFacts b).1
  simp only [generalChoices, and_self, if_true]
  split
  · rename_i h
    simp [h]
  · rename_i h
    simp [h, hn]

theorem mandatoryControls :
    forms ⟨"SAla", .tree, .high⟩ {} = ["SAlamaya"] ∧
    forms ⟨"darBa", .herb, .high⟩ { sense := .part } = ["darBamaya"] ∧
    vrddha "palASa" = false ∧ vrddha "SAla" = true ∧
    material ⟨"palASa", .tree, .low⟩ {} = [.mayat, .an, .anj] := by decide

def flour : Source := ⟨"pizwa", .other, .high⟩

-- coverage: 4.3.146 | flourModification | A non-name piṣṭa product replaces the ordinary optional pair by mandatory mayaṭ, excluding parts
theorem flourModification :
    generalChoices flour {} = [.mayat, .an] ∧
    forms flour {} = ["pizwamaya"] ∧
    material flour { sense := .part } = [] := by decide

-- coverage: 4.3.147 | flourName | The conventional cake name takes kan in place of the piṣṭa product mayaṭ, still requiring product sense and a genitive source
theorem flourName (c : Context) :
    .kan ∈ material flour c ↔
      c.genitive = true ∧ c.sense = .product ∧ c.conventionalName = true := by
  cases c with
  | mk g s reg u named =>
    cases g <;> cases s <;> cases named <;> simp [material, inScope, flour]

theorem cakeForm :
    forms flour { conventionalName := true, useAs := .food } = ["pizwaka"] := by decide

end Panini.Batch.B086
