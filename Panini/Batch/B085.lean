import Std

/-!
# Aṣṭādhyāyī 4.3.108–127 — selection of śaiṣika affixes

Text and carried terms in the project's pinned sūtra data:
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt

The Kāśikāvṛtti ad 4.3.108–127 supplies the semantic restrictions and examples.
https://www.ashtadhyayi.com/kashika/16?scroll=kashika-43108
See also the Kāśikā, Nyāsa and Bālamanoramā at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.110.htm
and the parallel 4.3.111 through 4.3.127 pages. In particular the ordering
in 110–111 is pairwise. The Kāśikā on 127 explicitly rejects such pairing,
invoking the additional ghoṣa reading. We include this gloss separately.
For 119 compare R. N. Sharma, The Aṣṭādhyāyī of Pāṇini, vol. IV (1999),
pp. 325–326. Only kṣudrā and bhramara are assigned honey examples here.

Input is an already analysed construction. Case refers to the expression in
the paraphrase, before deleting sup. The caller has chosen taddhita formation
under 4.1.82. The output lists the available affixes in this fragment, keeping
distinct markers even when the resulting sounds agree. An empty list means
no result in this fragment. It does not rule out an external prescription.
No general lexicon, accent, Vedic corpus test, later student suffix or complete
inflection is attempted. A small stem renderer below checks selected examples.
-/

namespace Panini.Batch.B085

inductive Vibhakti where
  | instrumental | genitive | other
  deriving DecidableEq, Repr

inductive Affix where
  | «aṇ» | «ḍhinuk» | «ṇini» | ini | tasi | yat | cha | «vuñ» | «añ» | «ṭhak» | vun
  deriving DecidableEq, Repr

inductive Teacher where
  | «kalāpin» | chagalin | «pārāśarya» | «śilālin» | karmanda | «kṛśāśva»
  deriving DecidableEq, Repr

inductive Work where
  | vedic | «bhikṣuSūtra» | «naṭaSūtra» | other
  deriving DecidableEq, Repr

/-- Prokta in a context of study. Only the Vedic examples of the two pupils
are considered. The two manuals count as study texts per the gloss on 110.
Results outside these six special configurations are left to other rules. -/
def proclaimed : Teacher → Work → List Affix
  | .«kalāpin», .vedic => [.«aṇ»]
  | .chagalin, .vedic => [.«ḍhinuk»]
  | .«pārāśarya», .«bhikṣuSūtra» | .«śilālin», .«naṭaSūtra» => [.«ṇini»]
  | .karmanda, .«bhikṣuSūtra» | .«kṛśāśva», .«naṭaSūtra» => [.ini]
  | _, _ => []

inductive Landmark where
  | «sudāman» | himavat | uras
  deriving DecidableEq, Repr

/-- Natural numbers are identifiers of direction classes, not angles.
Uras changes the adjective alone. The extra indeclinable is retained. -/
def directional (l : Landmark) (origin target : Nat) : List Affix :=
  if origin = target then
    [if l = .uras then .yat else .«aṇ», .tasi]
  else []

inductive Scholar where
  | «pāṇini» | «āpiśali»
  deriving DecidableEq, Repr

inductive Learning where
  | independently | byInstruction
  deriving DecidableEq, Repr

/-- The two worked backgrounds for yathāvihita are vṛddha Pāṇini (4.2.114)
and the iñ stem Āpiśali (4.2.112, inheriting gotre from 4.2.111 in the
project's numbering). See also the Kāśikā ad 4.3.101, 115. -/
def discovered (s : Scholar) (how : Learning) : List Affix :=
  match how with
  | .byInstruction => []
  | .independently => [match s with | .«pāṇini» => .cha | .«āpiśali» => .«aṇ»]

inductive Maker where
  | vararuci | «takṣan» | «makṣikā»
  | «kulāla» | «caṇḍāla» | «niṣāda» | «kumbhakāra» | «śvapāka»
  | «kṣudrā» | bhramara | «vaṭara» | «pādapa»
  deriving DecidableEq, Repr

inductive Product where
  | verses | treatise | palace | honey | artifact | otherProduct
  deriving DecidableEq, Repr

inductive Usage where
  | description | establishedName
  deriving DecidableEq, Repr

/-- A sample of kulālādi, the four stems in 119 and the honey of 117.
The maker is interpreted in the sense relevant to the attested name.
The existence of a naming convention is a semantic input. -/
def namedProduct : Product → Maker → List Affix
  | .honey, .«makṣikā» => [.«aṇ»]
  | .artifact, .«kulāla» | .artifact, .«caṇḍāla» | .artifact, .«niṣāda»
  | .artifact, .«kumbhakāra» | .artifact, .«śvapāka» => [.«vuñ»]
  | .honey, .«kṣudrā» | .honey, .bhramara | .otherProduct, .«vaṭara»
  | .otherProduct, .«pādapa» => [.«añ»]
  | _, _ => []

/-- Restrict book authorship to Vararuci, and non-text names to the
selected producers. The palace is the counterexample in the Kāśikā on 116. -/
def produced (m : Maker) (p : Product) (u : Usage) : List Affix :=
  match p with
  | .verses | .treatise => if m = .vararuci then [.«aṇ»] else []
  | .honey | .artifact | .otherProduct =>
    if u = .establishedName then namedProduct p m else []
  | .palace => []

inductive Draught where
  | «aśva» | «uṣṭra» | gardabha
  deriving DecidableEq, Repr

inductive FirstMember where
  | bare | parama | uttama | animal (d : Draught)
  deriving DecidableEq, Repr

inductive Part where
  | wheel | yoke
  deriving DecidableEq, Repr

/-- The paired nouns are already parsed as a dvandva, with no claim
about how the compound was formed. -/
inductive Pair where
  | «kākaUlūka» | «atriBharadvāja» | «kutsaKuśika» | devaAsura | «rakṣasAsura»
  deriving DecidableEq, Repr

inductive Prior where
  | «añ» | «yañ» | «iñ» | phin | «aṇ»
  deriving DecidableEq, Repr

inductive Corporate where
  | association | externalBrand | intrinsicMark | settlementByGloss
  deriving DecidableEq, Repr

inductive Base where
  | upagu | ratha (first : FirstMember) | draught (d : Draught)
  | adhvaryu | «pariṣad» | hala | «sīra»
  | dvandva (p : Pair) | gotra (ending : Prior) | «caraṇa»
  deriving DecidableEq, Repr

inductive Referent where
  | property | part (piece : Part) | load | hostility | marriage
  | dharma | recitation | corporate (kind : Corporate) | proximity
  deriving DecidableEq, Repr

/-- Kāśikā on 121 allows parama- and uttama-ratha through the extension to
stems ending in ratha. Patra in 122 is a semantic class of draught animals. -/
def chariot (first : FirstMember) : Affix :=
  match first with
  | .animal _ => .«añ»
  | _ => .yat

/-- The vārttika in the Kāśikā on 125 bars vun for hostility in the two
listed examples. Bālamanoramā explicitly retains it for devāsura marriage. -/
def paired (p : Pair) : Referent → List Affix
  | .hostility =>
    if p = .devaAsura ∨ p = .«rakṣasAsura» then [.«aṇ»] else [.vun]
  | .marriage => [.vun]
  | _ => []

def lineage (prior : Prior) (r : Referent) : Affix :=
  match r with
  | .corporate _ =>
    match prior with
    | .«añ» | .«yañ» | .«iñ» => .«aṇ»
    | _ => .«vuñ»
  | _ => .«vuñ»

/-- The residual genitive relation. For Upagu and the simple stems we
sample ordinary belonging. For gotras we also test 127. For caraṇas, the
restriction to dharma and āmnāya is from the Kāśikā ad 126. -/
def related : Base → Referent → List Affix
  | .upagu, .property => [.«aṇ»]
  | .ratha first, .part _ => [chariot first]
  | .draught _, .load | .adhvaryu, .property | .«pariṣad», .property => [.«añ»]
  | .hala, .property | .«sīra», .property => [.«ṭhak»]
  | .dvandva p, r => paired p r
  | .gotra e, .property => [lineage e .property]
  | .gotra e, .corporate k => [lineage e (.corporate k)]
  | .«caraṇa», .dharma | .«caraṇa», .recitation => [.«vuñ»]
  | _, _ => []

inductive Reading where
  | taught (speaker : Teacher) (work : Work)
  | direction (landmark : Landmark) (origin target : Nat)
  | discovery (scholar : Scholar) (how : Learning)
  | making (maker : Maker) (product : Product) (usage : Usage)
  | belonging (base : Base) (referent : Referent)
  deriving Repr

def governing : Reading → Vibhakti
  | .belonging .. => .genitive
  | _ => .instrumental

def options : Reading → List Affix
  | .taught s w => proclaimed s w
  | .direction l x y => directional l x y
  | .discovery s m => discovered s m
  | .making m p u => produced m p u
  | .belonging b r => related b r

def select (c : Vibhakti) (q : Reading) : List Affix :=
  if c = governing q then options q else []

theorem mem_select (a : Affix) (c : Vibhakti) (q : Reading) :
    a ∈ select c q ↔ c = governing q ∧ a ∈ options q := by
  unfold select
  split <;> simp_all

theorem case_unique {c d : Vibhakti} {a b : Affix} {q : Reading}
    (h : a ∈ select c q) (k : b ∈ select d q) : c = d :=
  ((mem_select _ _ _).mp h).1.trans ((mem_select _ _ _).mp k).1.symm

-- coverage: 4.3.108 | kalapin_override | In the Vedic study sample Kalāpin takes aṇ and excludes the pupil affix ṇini.
theorem kalapin_override (c : Vibhakti) :
    (.«aṇ» ∈ select c (.taught .«kalāpin» .vedic) ↔ c = .instrumental) ∧
    .«ṇini» ∉ select c (.taught .«kalāpin» .vedic) := by
  simp [mem_select, governing, options, proclaimed]

-- coverage: 4.3.109 | chagalin_override | The Vedic Chagalin case alone yields ḍhinuk within the study sample.
theorem chagalin_override (c : Vibhakti) (s : Teacher) (w : Work) :
    .«ḍhinuk» ∈ select c (.taught s w) ↔
      c = .instrumental ∧ s = .chagalin ∧ w = .vedic := by
  cases s <;> cases w <;> simp [mem_select, governing, options, proclaimed]

-- coverage: 4.3.110 | ordered_nini | Ṇini resumes exactly for the two corresponding teacher and manual pairs in this sample.
theorem ordered_nini (c : Vibhakti) (s : Teacher) (w : Work) :
    .«ṇini» ∈ select c (.taught s w) ↔ c = .instrumental ∧
      ((s = .«pārāśarya» ∧ w = .«bhikṣuSūtra») ∨ (s = .«śilālin» ∧ w = .«naṭaSūtra»)) := by
  cases s <;> cases w <;> simp [mem_select, governing, options, proclaimed]

-- coverage: 4.3.111 | ordered_ini | Ini uses the inherited order of the two manuals for Karmanda and Kṛśāśva.
theorem ordered_ini (c : Vibhakti) (s : Teacher) (w : Work) :
    .ini ∈ select c (.taught s w) ↔ c = .instrumental ∧
      ((s = .karmanda ∧ w = .«bhikṣuSūtra») ∨ (s = .«kṛśāśva» ∧ w = .«naṭaSūtra»)) := by
  cases s <;> cases w <;> simp [mem_select, governing, options, proclaimed]

-- coverage: 4.3.112 | ordinary_direction | Sudāman and Himavat get aṇ exactly with equal directions and instrumental case.
theorem ordinary_direction (c : Vibhakti) (l : Landmark) (x y : Nat) :
    .«aṇ» ∈ select c (.direction l x y) ↔ c = .instrumental ∧ x = y ∧ l ≠ .uras := by
  by_cases h : x = y <;> cases l <;> simp [mem_select, governing, options, directional, h]

-- coverage: 4.3.113 | additional_tasi | Tasi is available alongside the adjective at each sampled landmark with equal directions.
theorem additional_tasi (c : Vibhakti) (l : Landmark) (x y : Nat) :
    .tasi ∈ select c (.direction l x y) ↔ c = .instrumental ∧ x = y := by
  by_cases h : x = y <;> simp [mem_select, governing, options, directional, h]

-- coverage: 4.3.114 | uras_exception | For uras yat takes the place of aṇ while preserving the tasi alternative.
theorem uras_exception (x : Nat) :
    select .instrumental (.direction .uras x x) = [.yat, .tasi] ∧
    .«aṇ» ∉ select .instrumental (.direction .uras x x) := by
  simp [select, governing, options, directional]

-- coverage: 4.3.115 | discovery_without_instruction | Only independent discovery licenses the two sampled scholars' respective background affixes.
theorem discovery_without_instruction (c : Vibhakti) (s : Scholar) (how : Learning) :
    select c (.discovery s how) =
      (if c = .instrumental ∧ how = .independently then
         [if s = .«pāṇini» then Affix.cha else .«aṇ»] else []) := by
  cases c <;> cases s <;> cases how <;> decide

-- coverage: 4.3.116 | textual_creation | In ordinary description Vararuci's verses or treatise qualify, a carpenter's palace does not.
theorem textual_creation (c : Vibhakti) (p : Product) :
    (.«aṇ» ∈ select c (.making .vararuci p .description) ↔
      c = .instrumental ∧ (p = .verses ∨ p = .treatise)) ∧
    select c (.making .«takṣan» .palace .description) = [] := by
  cases c <;> cases p <;> decide

-- coverage: 4.3.117 | honey_name | The name for honey from makṣikā needs conventional naming and an instrumental, without a book requirement.
theorem honey_name (c : Vibhakti) (u : Usage) :
    .«aṇ» ∈ select c (.making .«makṣikā» .honey u) ↔
    c = .instrumental ∧ u = .establishedName := by
  cases c <;> cases u <;> decide

-- coverage: 4.3.118 | kulaladi_name | For named artifacts vuñ is confined to the five included kulālādi makers.
theorem kulaladi_name (c : Vibhakti) (u : Usage) (m : Maker) :
    .«vuñ» ∈ select c (.making m .artifact u) ↔
    c = .instrumental ∧ u = .establishedName ∧
      m ∈ [Maker.«kulāla», .«caṇḍāla», .«niṣāda», .«kumbhakāra», .«śvapāka»] := by
  cases u <;> cases m <;> simp [mem_select, governing, options, produced, namedProduct]

-- coverage: 4.3.119 | product_exception | Four specified stems select añ in their respective product names, distinct from ordinary aṇ.
theorem product_exception (c : Vibhakti) (u : Usage) (m : Maker) :
    (.«añ» ∈ select c (.making m .honey u) ∨
     .«añ» ∈ select c (.making m .otherProduct u)) ↔
    c = .instrumental ∧ u = .establishedName ∧
      m ∈ [Maker.«kṣudrā», .bhramara, .«vaṭara», .«pādapa»] := by
  cases u <;> cases m <;> simp [mem_select, governing, options, produced, namedProduct]

-- coverage: 4.3.120 | genitive_relation | Every sampled belonging construction requires the genitive, with ordinary Upagu property distinguished from proximity.
theorem genitive_relation (c : Vibhakti) (b : Base) (r : Referent) :
    (select c (.belonging b r) ≠ [] → c = .genitive) ∧
    (.«aṇ» ∈ select c (.belonging .upagu .property) ↔ c = .genitive) ∧
    select c (.belonging .upagu .proximity) = [] := by
  cases c <;> simp [select, governing, options, related]

-- coverage: 4.3.121 | chariot_part | Yat on bare, parama- or uttama-ratha is limited to a wheel or yoke in the model.
theorem chariot_part (c : Vibhakti) (r : Referent) (first : FirstMember)
    (h : first = .bare ∨ first = .parama ∨ first = .uttama) :
    .yat ∈ select c (.belonging (.ratha first) r) ↔
      c = .genitive ∧ (∃ p, r = .part p) := by
  rcases h with rfl | rfl | rfl <;> cases r <;>
    simp [mem_select, governing, options, related, chariot]

-- coverage: 4.3.122 | animal_first | An animal first member changes the chariot-part affix from yat to añ.
theorem animal_first (d : Draught) (p : Part) :
    select .genitive (.belonging (.ratha .bare) (.part p)) = [.yat] ∧
    select .genitive (.belonging (.ratha (.animal d)) (.part p)) = [.«añ»] :=
  ⟨rfl, rfl⟩

-- coverage: 4.3.123 | load_only | The three draught nouns require a load for añ, while adhvaryu and pariṣad have simple property examples.
theorem load_only (c : Vibhakti) (d : Draught) (r : Referent) :
    (.«añ» ∈ select c (.belonging (.draught d) r) ↔ c = .genitive ∧ r = .load) ∧
    select .genitive (.belonging .adhvaryu .property) = [.«añ»] ∧
    select .genitive (.belonging .«pariṣad» .property) = [.«añ»] := by
  cases r <;> simp [mem_select, governing, options, related, select]

-- coverage: 4.3.124 | plough_affix | Both plough stems replace ordinary aṇ by ṭhak for the sampled genitive relation.
theorem plough_affix (c : Vibhakti) (b : Base) (h : b = .hala ∨ b = .«sīra») :
    (.«ṭhak» ∈ select c (.belonging b .property) ↔ c = .genitive) ∧
    .«aṇ» ∉ select c (.belonging b .property) := by
  rcases h with rfl | rfl <;> simp [mem_select, governing, options, related]

-- coverage: 4.3.125 | dvandva_restriction | In five dvandvas vun covers marriage or hostility with the two documented hostility exclusions.
theorem dvandva_restriction (c : Vibhakti) (p : Pair) (r : Referent) :
    .vun ∈ select c (.belonging (.dvandva p) r) ↔ c = .genitive ∧
      (r = .marriage ∨ (r = .hostility ∧ p ≠ .devaAsura ∧ p ≠ .«rakṣasAsura»)) := by
  cases r <;> simp [mem_select, governing, options, related, paired]
  cases p <;> simp

-- coverage: 4.3.126 | lineage_and_school | Lineage property gets vuñ, and the school branch is restricted to dharma or recitation.
theorem lineage_and_school (c : Vibhakti) (e : Prior) (r : Referent) :
    (.«vuñ» ∈ select c (.belonging (.gotra e) .property) ↔ c = .genitive) ∧
    (.«vuñ» ∈ select c (.belonging .«caraṇa» r) ↔
       c = .genitive ∧ (r = .dharma ∨ r = .recitation)) := by
  cases r <;> simp [mem_select, governing, options, related, lineage]

-- coverage: 4.3.127 | all_corporate_readings | Each corporate reading changes vuñ to aṇ for all three eligible prior affixes, including the ghoṣa gloss.
theorem all_corporate_readings (e : Prior) (k : Corporate) :
    select .genitive (.belonging (.gotra e) (.corporate k)) =
      (if e = .«añ» ∨ e = .«yañ» ∨ e = .«iñ» then [.«aṇ»] else [.«vuñ»]) := by
  cases e <;> rfl

/-!
## Checks on unaccented outputs

Only the finite inputs supplied by `spelling` are supported. These string
operations combine several later steps. They are a check on the effect of
choosing different affixes, without a claim to verify the auxiliary rules.
We use first-vowel vṛddhi (7.2.117–118), the special -in losses in the
commentaries on 108–110, final vowel loss (6.4.148), y-loss for Pārāśarya
(6.4.151), and the attested stems in the above Kāśikā. See also
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.148.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.1.htm
and the Nyāsa ad 4.3.125 on the feminine in -ikā. Outputs precede case
inflection, final sandhi, and ṇatva in inflected forms.
-/

private def draughtName : Draught → String
  | .«aśva» => "aśva"
  | .«uṣṭra» => "uṣṭra"
  | .gardabha => "gardabha"

private def spelling : Reading → Option String
  | .taught .«kalāpin» _ => some "kalāpin"
  | .taught .chagalin _ => some "chagalin"
  | .taught .«pārāśarya» _ => some "pārāśarya"
  | .taught .«śilālin» _ => some "śilālin"
  | .taught .karmanda _ => some "karmanda"
  | .taught .«kṛśāśva» _ => some "kṛśāśva"
  | .direction .uras _ _ => some "uras"
  | .discovery .«pāṇini» _ => some "pāṇini"
  | .discovery .«āpiśali» _ => some "āpiśali"
  | .making .vararuci .. => some "vararuci"
  | .making .«makṣikā» .. => some "makṣikā"
  | .making .«kulāla» .. => some "kulāla"
  | .making .«kṣudrā» .. => some "kṣudrā"
  | .making .bhramara .. => some "bhramara"
  | .making .«vaṭara» .. => some "vaṭara"
  | .making .«pādapa» .. => some "pādapa"
  | .belonging .upagu _ => some "upagu"
  | .belonging (.ratha f) _ =>
      let first := match f with
        | .bare => ""
        | .parama => "parama"
        | .uttama => "uttama"
        | .animal d => draughtName d
      some (first ++ "ratha")
  | .belonging (.draught d) _ => some (draughtName d)
  | .belonging .adhvaryu _ => some "adhvaryu"
  | .belonging .«pariṣad» _ => some "pariṣad"
  | .belonging .hala _ => some "hala"
  | .belonging .«sīra» _ => some "sīra"
  | .belonging (.dvandva .«kākaUlūka») _ => some "kākolūka"
  | .belonging (.dvandva .devaAsura) _ => some "devāsura"
  | _ => none

private def gradeFirst : List Char → List Char
  | [] => []
  | 'a' :: t | 'ā' :: t => 'ā' :: t
  | 'i' :: t | 'ī' :: t | 'e' :: t => 'a' :: 'i' :: t
  | 'u' :: t => 'a' :: 'u' :: t
  | c :: t => c :: gradeFirst t

private def prepare (s : String) : List Char :=
  match s.toList.reverse with
  | 'n' :: 'i' :: t | 'a' :: 'y' :: t => t.reverse
  | 'a' :: t | 'ā' :: t | 'i' :: t => t.reverse
  | 'u' :: t => t.reverse ++ ['a', 'v']
  | _ => s.toList

private def attach (s : String) (f : Affix) : String :=
  let plain := prepare s
  let strong := gradeFirst plain
  match f with
  | .«aṇ» | .«añ» => String.mk strong ++ "a"
  | .«ḍhinuk» => String.mk strong ++ "eyin"
  | .«ṇini» => String.mk strong ++ "in"
  | .ini => String.mk plain ++ "in"
  | .tasi => String.mk plain ++ "tas"
  | .yat => String.mk plain ++ "ya"
  | .cha => String.mk plain ++ "īya"
  | .«vuñ» => String.mk strong ++ "aka"
  | .«ṭhak» => String.mk strong ++ "ika"
  | .vun => String.mk plain ++ "ikā"

/-- None marks an unsupported spelling. Some [] is a supported spelling
with no affix licensed in the fragment. -/
def stems (c : Vibhakti) (q : Reading) : Option (List String) :=
  (spelling q).map fun s => (select c q).map (attach s)

theorem stems_require_case (q : Reading) (c : Vibhakti)
    (result : String) (tail : List String)
    (h : stems c q = some (result :: tail)) : c = governing q := by
  by_cases correct : c = governing q
  · exact correct
  · cases hs : spelling q <;> simp [stems, hs, select, correct] at h

theorem study_stems :
    stems .instrumental (.taught .«kalāpin» .vedic) = some ["kālāpa"] ∧
    stems .instrumental (.taught .chagalin .vedic) = some ["chāgaleyin"] ∧
    stems .instrumental (.taught .«pārāśarya» .«bhikṣuSūtra») = some ["pārāśarin"] ∧
    stems .instrumental (.taught .«śilālin» .«naṭaSūtra») = some ["śailālin"] ∧
    stems .instrumental (.taught .karmanda .«bhikṣuSūtra») = some ["karmandin"] ∧
    stems .instrumental (.taught .«kṛśāśva» .«naṭaSūtra») = some ["kṛśāśvin"] ∧
    stems .instrumental (.taught .«kṛśāśva» .«bhikṣuSūtra») = some [] := by decide

theorem discovery_and_creation_stems :
    stems .instrumental (.direction .uras 1 1) = some ["urasya", "urastas"] ∧
    stems .instrumental (.direction .uras 1 2) = some [] ∧
    stems .instrumental (.discovery .«pāṇini» .independently) = some ["pāṇinīya"] ∧
    stems .instrumental (.discovery .«āpiśali» .independently) = some ["āpiśala"] ∧
    stems .instrumental (.making .vararuci .verses .description) = some ["vāraruca"] ∧
    stems .instrumental (.making .«makṣikā» .honey .establishedName) = some ["mākṣika"] ∧
    stems .instrumental (.making .«kulāla» .artifact .establishedName) = some ["kaulālaka"] ∧
    stems .instrumental (.making .«kṣudrā» .honey .establishedName) = some ["kṣaudra"] ∧
    stems .instrumental (.making .bhramara .honey .establishedName) = some ["bhrāmara"] ∧
    stems .instrumental (.making .«vaṭara» .otherProduct .establishedName) = some ["vāṭara"] ∧
    stems .instrumental (.making .«pādapa» .otherProduct .establishedName) = some ["pādapa"] := by decide

theorem chariot_stems :
    stems .genitive (.belonging (.ratha .bare) (.part .wheel)) = some ["rathya"] ∧
    stems .genitive (.belonging (.ratha .parama) (.part .yoke)) = some ["paramarathya"] ∧
    stems .genitive (.belonging (.ratha (.animal .«aśva»)) (.part .wheel)) = some ["āśvaratha"] ∧
    stems .genitive (.belonging (.ratha (.animal .«uṣṭra»)) (.part .wheel)) = some ["auṣṭraratha"] ∧
    stems .genitive (.belonging (.ratha (.animal .gardabha)) (.part .wheel)) = some ["gārdabharatha"] ∧
    stems .genitive (.belonging (.draught .«aśva») .load) = some ["āśva"] ∧
    stems .genitive (.belonging (.draught .«aśva») (.part .wheel)) = some [] := by decide

theorem other_genitive_stems :
    stems .genitive (.belonging .upagu .property) = some ["aupagava"] ∧
    stems .genitive (.belonging .adhvaryu .property) = some ["ādhvaryava"] ∧
    stems .genitive (.belonging .«pariṣad» .property) = some ["pāriṣada"] ∧
    stems .genitive (.belonging .hala .property) = some ["hālika"] ∧
    stems .genitive (.belonging .«sīra» .property) = some ["sairika"] ∧
    stems .genitive (.belonging (.dvandva .«kākaUlūka») .hostility) = some ["kākolūkikā"] ∧
    stems .genitive (.belonging (.dvandva .devaAsura) .hostility) = some ["daivāsura"] ∧
    stems .genitive (.belonging (.dvandva .devaAsura) .marriage) = some ["devāsurikā"] := by decide

end Panini.Batch.B085
