import Std

/-!
# Taddhita selection and stem formation, Aṣṭādhyāyī 4.2.13–32

The inputs are a lower-case precomposed IAST lemma, its supporting case in
the paraphrase, and an independently supplied meaning. The output lists
choices **within** the derived expression. The option of using the original
paraphrase (4.1.82) lies outside this list. The default affix here is aṇ
(4.1.83). Empty output means no analysis in this fragment.

This is a closed sample lexicon. It includes the named exceptions, some
default examples and negative tests, with no open-world inference for a
new lemma. The locative governs 4.2.14–20. In 4.2.21 the *full moon*
is nominative even though the target is the interval in which it occurs.
The rule about deities uses nominative input too, but drops the naming
condition. We model sacrificial recipients only, omitting extended readings
such as the deity praised in a mantra. We use the Kāśikā's shared bhakṣa
condition through 4.2.20, with gruel among the prepared foods. We do not
adjudicate the wider reading of 4.2.20, or model supplementary vārttikas.

Sources for the reading and examples
* Kāśikāvṛtti, 4.2.13–32, especially the case continuations, counterexamples,
  and the two affixes for **each** base in 4.2.27–28.
  https://ashtadhyayi.com/kashika/15
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
* Siddhāntakaumudī 1214–1235, including the t-final ṭhak substitution
  in 1221 and the special treatment of pitṛ in 1234.
  https://ashtadhyayi.com/kaumudi/27
  https://www.premabase.com/siddhanta-kaumudi/p28/textbook/index.html
* On ka as Prajāpati and the intermediate ki, kai, kāya see
  https://sanskritvidya.com/panini/4/2/25

The small spelling transducer gives unaccented stems. It contracts later
sound rules into operations valid on the selected combinations only. It is
not a general sandhi algorithm, case parser or account of competing orders.
-/

namespace Panini.Batch.B073

inductive Case where
  | nom | acc | instr | dat | abl | gen | loc
  deriving DecidableEq, Repr

inductive Spouse where
  | husband | wife
  deriving DecidableEq, Repr

inductive Interval where
  | halfMonth | month | year | tenNights | wageMonth
  deriving DecidableEq, Repr

inductive Role where
  | sacrificialRecipient | familyMember | ordinaryOwner
  deriving DecidableEq, Repr

/-- Each reading describes the referent of the derivative. In the wedding
reading the count concerns the bride, whichever spouse is described. -/
inductive Reading where
  | wedding (who : Spouse) (bridesPreviousHusbands : Nat)
  | portioned
  | sleeper (prescribedVow : Bool)
  | prepared (food : Bool)
  | fullMoonIn (span : Interval) (conventionalName : Bool)
  | belongsTo (role : Role)
  deriving DecidableEq, Repr

inductive Affix where
  | «aṇ» | yat | «ṭhak» | «ḍhañ» | ghan | gha | cha | «ṭyaṇ»
  deriving DecidableEq, Repr

def supportingCase : Reading → Case
  | .wedding .husband _ => .acc
  | .wedding .wife _ => .nom
  | .portioned | .sleeper _ | .prepared _ => .loc
  | .fullMoonIn .. | .belongsTo _ => .nom

def calendar : Interval → Bool
  | .month | .halfMonth | .year => true
  | .tenNights | .wageMonth => false

def fits : Reading → Bool
  | .wedding _ n => decide (n = 0)
  | .portioned => true
  | .sleeper vow => vow
  | .prepared food => food
  | .fullMoonIn span named => calendar span && named
  | .belongsTo role => decide (role = .sacrificialRecipient)

def permit (p : Prop) [Decidable p] (xs : List Affix) : List Affix :=
  if p then xs else []

theorem mem_permit (a : Affix) (p : Prop) [Decidable p] (xs : List Affix) :
    a ∈ permit p xs ↔ p ∧ a ∈ xs := by
  by_cases h : p <;> simp [permit, h]

def optionalMoons := ["phālgunī", "śravaṇā", "kārttikī", "caitrī"]
def waters := ["aponapāt", "apānnapāt"]
def four := ["vāyu", "ṛtu", "pitṛ", "uṣas"]
def six := ["dyāvāpṛthivī", "śunāsīra", "marutvat", "agnīṣoma", "vāstoṣpati", "gṛhamedha"]

/-- Lists within a row are parallel alternatives, never successive
suffixes. The lexical classes in each meaning are disjoint. -/
def choices (b : String) : Reading → List Affix
  | .wedding .. => permit (b = "kumārī") [.«aṇ»]
  | .portioned => permit (b ∈ ["śarāva", "mallikā"]) [.«aṇ»]
  | .sleeper _ => permit (b = "sthaṇḍila") [.«aṇ»]
  | .prepared _ =>
    permit (b ∈ ["bhrāṣṭra", "kalaśa", "kumbha"]) [.«aṇ»] ++
    permit (b ∈ ["śūla", "ukhā"]) [.yat] ++
    permit (b = "dadhi") [.«ṭhak»] ++
    permit (b = "udaśvit") [.«aṇ», .«ṭhak»] ++
    permit (b = "kṣīra") [.«ḍhañ»]
  | .fullMoonIn .. =>
    permit (b = "pauṣī") [.«aṇ»] ++
    permit (b ∈ ["āgrahāyaṇī", "aśvattha"]) [.«ṭhak»] ++
    permit (b ∈ optionalMoons) [.«aṇ», .«ṭhak»]
  | .belongsTo _ =>
    permit (b ∈ ["indra", "ka"]) [.«aṇ»] ++
    permit (b = "śukra") [.ghan] ++
    permit (b ∈ waters) [.gha, .cha] ++
    permit (b = "mahendra") [.gha, .«aṇ», .cha] ++
    permit (b = "soma") [.«ṭyaṇ»] ++
    permit (b ∈ four) [.yat] ++
    permit (b ∈ six) [.yat, .cha]

def select (b : String) (c : Case) (r : Reading) : List Affix :=
  permit (c = supportingCase r ∧ fits r = true) (choices b r)

theorem wrong_case (b : String) (c : Case) (r : Reading) (h : c ≠ supportingCase r) :
    select b c r = [] := by
  simp [select, permit, h]

theorem wrong_sense (b : String) (c : Case) (r : Reading) (h : fits r = false) :
    select b c r = [] := by
  simp [select, permit, h]

/-! ## Form the stem from the selected base and affix -/

/-- The special bases arise with attachment. We use apānnapāt for the
second name, with the nasal already assimilated in both input and output. -/
def attachedBase (b : String) (a : Affix) : String :=
  if a = .«aṇ» ∧ b = "ka" then "ki"
  else if a = .gha ∨ a = .cha then
    if b = "aponapāt" then "aponaptṛ"
    else if b = "apānnapāt" then "apānnaptṛ"
    else b
  else b

def strengthens : Affix → Bool
  | .«aṇ» | .«ṭhak» | .«ḍhañ» | .«ṭyaṇ» => true
  | _ => false

/-- First-vowel vṛddhi on the relevant inputs. Initial ai and au are
already strong, so the two letters of each must stay together. -/
def strengthen : List Char → List Char
  | [] => []
  | 'a' :: 'i' :: cs => 'a' :: 'i' :: cs
  | 'a' :: 'u' :: cs => 'a' :: 'u' :: cs
  | 'a' :: cs | 'ā' :: cs => 'ā' :: cs
  | 'i' :: cs | 'ī' :: cs | 'e' :: cs => 'a' :: 'i' :: cs
  | 'u' :: cs | 'ū' :: cs | 'o' :: cs => 'a' :: 'u' :: cs
  | c :: cs => c :: strengthen cs

/-- Join to a following suffix on the selected inputs. Final ai (kai)
gives āy. Final u before yat gives av. The r here covers both the
pitṛ + yat boundary and ṛ before the vowel of iya or īya. -/
def joinBase (s : List Char) : List Char :=
  match s.reverse with
  | 'i' :: 'a' :: cs => cs.reverse ++ ['ā', 'y']
  | 'a' :: cs | 'ā' :: cs | 'i' :: cs | 'ī' :: cs => cs.reverse
  | 'u' :: cs => cs.reverse ++ ['a', 'v']
  | 'ṛ' :: cs => cs.reverse ++ ['r']
  | _ => s

def ending (s : List Char) : Affix → String
  | .«aṇ» => "a"
  | .«ṭhak» => if s.getLast? = some 't' then "ka" else "ika"
  | .«ḍhañ» => "eya"
  | .gha | .ghan => "iya"
  | .cha => "īya"
  | .yat | .«ṭyaṇ» => "ya"

def stem (b : String) (a : Affix) : String :=
  let base := (attachedBase b a).toList
  let graded := if strengthens a then strengthen base else base
  String.mk (joinBase graded) ++ ending graded a

/-- Output before gender and case endings, except that the two wedding
readings are distinguished here by also giving the feminine in -ī. -/
def forms (b : String) (c : Case) (r : Reading) : List String :=
  (select b c r).map fun a =>
    let x := stem b a
    match r with
    | .wedding .wife _ => String.mk (x.toList.dropLast ++ ['ī'])
    | _ => x

theorem count_forms (b : String) (c : Case) (r : Reading) :
    (forms b c r).length = (select b c r).length := by simp [forms]

/-! ## Marriage and the locative group -/

-- coverage: 4.2.13 | wedding_iff | Both spouse readings require no prior husband of the bride and distinct supporting cases of kumārī.
theorem wedding_iff (b : String) (c : Case) (who : Spouse) (n : Nat) (a : Affix) :
    a ∈ select b c (.wedding who n) ↔
      (c = (if who = .husband then .acc else .nom) ∧ n = 0) ∧
      b = "kumārī" ∧ a = .«aṇ» := by
  cases who <;> simp [select, mem_permit, supportingCase, fits, choices]

example : forms "kumārī" .acc (.wedding .husband 0) = ["kaumāra"] ∧
    forms "kumārī" .nom (.wedding .wife 0) = ["kaumārī"] ∧
    forms "kumārī" .acc (.wedding .husband 1) = [] := by decide

-- coverage: 4.2.14 | vessel_iff | Locative portioning in two sample vessels licenses aṇ, with the hand excluded.
theorem vessel_iff (b : String) (c : Case) (a : Affix) :
    a ∈ select b c .portioned ↔
      c = .loc ∧ (b = "śarāva" ∨ b = "mallikā") ∧ a = .«aṇ» := by
  simp [select, mem_permit, supportingCase, fits, choices]

example : forms "śarāva" .loc .portioned = ["śārāva"] ∧
    forms "pāṇi" .loc .portioned = [] := by decide

-- coverage: 4.2.15 | sleeper_iff | The sleeper on sthaṇḍila must be following a prescribed vow.
theorem sleeper_iff (b : String) (c : Case) (v : Bool) (a : Affix) :
    a ∈ select b c (.sleeper v) ↔
      (c = .loc ∧ v = true) ∧ b = "sthaṇḍila" ∧ a = .«aṇ» := by
  simp [select, mem_permit, supportingCase, fits, choices]

example : forms "sthaṇḍila" .loc (.sleeper true) = ["sthāṇḍila"] ∧
    forms "sthaṇḍila" .loc (.sleeper false) = [] := by decide

-- coverage: 4.2.16 | food_default | Aṇ for three sample preparation loci and the optional udaśvit branch requires food and locative.
theorem food_default (b : String) (c : Case) (f : Bool) :
    .«aṇ» ∈ select b c (.prepared f) ↔
      (c = .loc ∧ f = true) ∧ (b ∈ ["bhrāṣṭra", "kalaśa", "kumbha"] ∨ b = "udaśvit") := by
  simp [select, mem_permit, supportingCase, fits, choices]

-- coverage: 4.2.17 | food_yat | Yat is confined to the locative food preparation on śūla or in ukhā.
theorem food_yat (b : String) (c : Case) (f : Bool) :
    .yat ∈ select b c (.prepared f) ↔
      (c = .loc ∧ f = true) ∧ (b = "śūla" ∨ b = "ukhā") := by
  simp [select, mem_permit, supportingCase, fits, choices]

-- coverage: 4.2.18 | food_thak | Locative dadhi permits ṭhak alongside the extension to udaśvit, excluding instrumental dadhi.
theorem food_thak (b : String) (c : Case) (f : Bool) :
    .«ṭhak» ∈ select b c (.prepared f) ↔
      (c = .loc ∧ f = true) ∧ (b = "dadhi" ∨ b = "udaśvit") := by
  simp [select, mem_permit, supportingCase, fits, choices]

-- coverage: 4.2.19 | food_optional | Udaśvit alone supports both ṭhak and aṇ in the prepared food sample.
theorem food_optional (b : String) (c : Case) (f : Bool) :
    (.«aṇ» ∈ select b c (.prepared f) ∧ .«ṭhak» ∈ select b c (.prepared f)) ↔
      (c = .loc ∧ f = true) ∧ b = "udaśvit" := by
  rw [food_default, food_thak]
  constructor
  · rintro ⟨⟨h, hd⟩, _, (he | he)⟩
    · subst b
      simp at hd
    · exact ⟨h, he⟩
  · rintro ⟨h, he⟩
    exact ⟨⟨h, .inr he⟩, h, .inr he⟩

-- coverage: 4.2.20 | milk_affix | Kṣīra in the common locative prepared-food frame takes ḍhañ.
theorem milk_affix (b : String) (c : Case) (f : Bool) :
    .«ḍhañ» ∈ select b c (.prepared f) ↔ (c = .loc ∧ f = true) ∧ b = "kṣīra" := by
  simp [select, mem_permit, supportingCase, fits, choices]

example : forms "kumbha" .loc (.prepared true) = ["kaumbha"] ∧
    forms "kumbha" .loc (.prepared false) = [] ∧
    forms "śūla" .loc (.prepared true) = ["śūlya"] ∧
    forms "ukhā" .loc (.prepared true) = ["ukhya"] := by decide

example : forms "dadhi" .loc (.prepared true) = ["dādhika"] ∧
    forms "dadhi" .instr (.prepared true) = [] ∧
    forms "udaśvit" .loc (.prepared true) = ["audaśvita", "audaśvitka"] ∧
    forms "kṣīra" .loc (.prepared true) = ["kṣaireya"] := by decide

/-! ## Intervals named for the full moon -/

theorem calendar_iff (t : Interval) :
    calendar t = true ↔ t = .halfMonth ∨ t = .month ∨ t = .year := by
  cases t <;> decide

-- coverage: 4.2.21 | moon_default | Aṇ from pauṣī or the optional group needs the nominative full moon and a conventional calendar name.
theorem moon_default (b : String) (c : Case) (t : Interval) (n : Bool) :
    .«aṇ» ∈ select b c (.fullMoonIn t n) ↔
      (c = .nom ∧ calendar t = true ∧ n = true) ∧ (b = "pauṣī" ∨ b ∈ optionalMoons) := by
  simp [select, mem_permit, supportingCase, fits, choices]

theorem moon_thak (b : String) (c : Case) (t : Interval) (n : Bool) :
    .«ṭhak» ∈ select b c (.fullMoonIn t n) ↔
      (c = .nom ∧ calendar t = true ∧ n = true) ∧
      ((b = "āgrahāyaṇī" ∨ b = "aśvattha") ∨ b ∈ optionalMoons) := by
  simp [select, mem_permit, supportingCase, fits, choices]

-- coverage: 4.2.22 | moon_required | Āgrahāyaṇī and aśvattha alone take ṭhak with no aṇ alternative in the sample.
theorem moon_required (b : String) (c : Case) (t : Interval) (n : Bool) :
    (.«ṭhak» ∈ select b c (.fullMoonIn t n) ∧ .«aṇ» ∉ select b c (.fullMoonIn t n)) ↔
      (c = .nom ∧ calendar t = true ∧ n = true) ∧ (b = "āgrahāyaṇī" ∨ b = "aśvattha") := by
  rw [moon_thak, moon_default]
  constructor
  · rintro ⟨⟨h, (hb | hb)⟩, hn⟩
    · exact ⟨h, hb⟩
    · exact False.elim (hn ⟨h, .inr hb⟩)
  · rintro ⟨h, hb⟩
    refine ⟨⟨h, .inl hb⟩, ?_⟩
    rcases hb with rfl | rfl <;> simp [optionalMoons]

-- coverage: 4.2.23 | moon_optional | Both aṇ and ṭhak precisely for the four optional names in the calendar frame.
theorem moon_optional (b : String) (c : Case) (t : Interval) (n : Bool) :
    (.«aṇ» ∈ select b c (.fullMoonIn t n) ∧ .«ṭhak» ∈ select b c (.fullMoonIn t n)) ↔
      (c = .nom ∧ calendar t = true ∧ n = true) ∧ b ∈ optionalMoons := by
  rw [moon_default, moon_thak]
  constructor
  · rintro ⟨⟨h, (hb | hb)⟩, _, ht⟩
    · subst b
      simp [optionalMoons] at ht
    · exact ⟨h, hb⟩
  · rintro ⟨h, hb⟩
    exact ⟨⟨h, .inr hb⟩, h, .inr hb⟩

example : forms "pauṣī" .nom (.fullMoonIn .month true) = ["pauṣa"] ∧
    forms "pauṣī" .nom (.fullMoonIn .tenNights true) = [] ∧
    forms "aśvattha" .nom (.fullMoonIn .wageMonth true) = [] ∧
    forms "caitrī" .nom (.fullMoonIn .month false) = [] := by decide

example : forms "āgrahāyaṇī" .nom (.fullMoonIn .year true) = ["āgrahāyaṇika"] ∧
    forms "aśvattha" .nom (.fullMoonIn .halfMonth true) = ["āśvatthika"] ∧
    forms "phālgunī" .nom (.fullMoonIn .month true) = ["phālguna", "phālgunika"] ∧
    forms "śravaṇā" .nom (.fullMoonIn .month true) = ["śrāvaṇa", "śrāvaṇika"] := by decide

example : forms "kārttikī" .nom (.fullMoonIn .month true) = ["kārttika", "kārttikika"] ∧
    forms "caitrī" .nom (.fullMoonIn .month true) = ["caitra", "caitrika"] := by decide

/-! ## An offering and its deity -/

def offering := Reading.belongsTo .sacrificialRecipient

-- coverage: 4.2.24 | recipient_default | The default aṇ and its retention for Mahendra require a nominative sacrificial recipient.
theorem recipient_default (b : String) (c : Case) (r : Role) :
    .«aṇ» ∈ select b c (.belongsTo r) ↔
      (c = .nom ∧ r = .sacrificialRecipient) ∧
      ((b = "indra" ∨ b = "ka") ∨ b = "mahendra") := by
  simp [select, mem_permit, supportingCase, fits, choices]

example : forms "indra" .nom offering = ["aindra"] ∧
    forms "indra" .gen offering = [] ∧
    forms "indra" .nom (.belongsTo .ordinaryOwner) = [] ∧
    forms "pitṛ" .nom (.belongsTo .familyMember) = [] := by decide

-- coverage: 4.2.25 | ka_steps | Ka as Prajāpati gives ki with aṇ, kai by strengthening and the stem kāya.
theorem ka_steps :
    select "ka" .nom offering = [.«aṇ»] ∧
    attachedBase "ka" .«aṇ» = "ki" ∧
    String.mk (strengthen (attachedBase "ka" .«aṇ»).toList) = "kai" ∧
    forms "ka" .nom offering = ["kāya"] ∧
    forms "ka" .nom (.belongsTo .ordinaryOwner) = [] := by decide

-- coverage: 4.2.26 | recipient_ghan | Ghan is specific to śukra in the sacrificial recipient reading.
theorem recipient_ghan (b : String) (c : Case) (r : Role) :
    .ghan ∈ select b c (.belongsTo r) ↔
      (c = .nom ∧ r = .sacrificialRecipient) ∧ b = "śukra" := by
  simp [select, mem_permit, supportingCase, fits, choices]

example : forms "śukra" .nom offering = ["śukriya"] := by decide

-- coverage: 4.2.27 | recipient_gha | Gha is available for both water deity names and, by the later rule, Mahendra.
theorem recipient_gha (b : String) (c : Case) (r : Role) :
    .gha ∈ select b c (.belongsTo r) ↔
      (c = .nom ∧ r = .sacrificialRecipient) ∧ (b ∈ waters ∨ b = "mahendra") := by
  simp [select, mem_permit, supportingCase, fits, choices]

-- coverage: 4.2.28 | water_both | Each of the two names independently has gha and cha, with no residual default.
theorem water_both (b : String) (h : b ∈ waters) :
    select b .nom offering = [.gha, .cha] ∧
    (forms b .nom offering).length = 2 ∧
    stem b .gha ≠ stem b .cha := by
  simp [waters] at h
  rcases h with rfl | rfl <;> decide

example : forms "aponapāt" .nom offering = ["aponaptriya", "aponaptrīya"] ∧
    forms "apānnapāt" .nom offering = ["apānnaptriya", "apānnaptrīya"] := by decide

-- coverage: 4.2.29 | mahendra_triple | Only Mahendra combines gha and aṇ in the sample, and it also retains cha.
theorem mahendra_triple (b : String) (c : Case) (r : Role) :
    (.gha ∈ select b c (.belongsTo r) ∧ .«aṇ» ∈ select b c (.belongsTo r)) ↔
      (b = "mahendra" ∧ c = .nom ∧ r = .sacrificialRecipient ∧
        select b c (.belongsTo r) = [.gha, .«aṇ», .cha]) := by
  rw [recipient_gha, recipient_default]
  constructor
  · rintro ⟨⟨⟨rfl, rfl⟩, (hb | rfl)⟩, _, ha⟩
    · simp [waters] at hb
      rcases hb with rfl | rfl <;> simp at ha
    · decide
  · rintro ⟨rfl, rfl, rfl, _⟩
    decide

example : forms "mahendra" .nom offering = ["mahendriya", "māhendra", "mahendrīya"] := by
  decide

-- coverage: 4.2.30 | soma_affix | Ṭyaṇ belongs to soma alone in the sacrificial context and triggers initial strengthening.
theorem soma_affix (b : String) (c : Case) (r : Role) :
    (.«ṭyaṇ» ∈ select b c (.belongsTo r) ↔
      (c = .nom ∧ r = .sacrificialRecipient) ∧ b = "soma") ∧
    forms "soma" .nom offering = ["saumya"] := by
  constructor
  · simp [select, mem_permit, supportingCase, fits, choices]
  · decide

-- coverage: 4.2.31 | recipient_yat | Yat requires the nominative deity relation and one of the four named bases or six following extensions.
theorem recipient_yat (b : String) (c : Case) (r : Role) :
    .yat ∈ select b c (.belongsTo r) ↔
      (c = .nom ∧ r = .sacrificialRecipient) ∧ (b ∈ four ∨ b ∈ six) := by
  simp [select, mem_permit, supportingCase, fits, choices]

theorem four_single (b : String) (h : b ∈ four) :
    select b .nom offering = [.yat] := by
  simp [four] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide

example : forms "vāyu" .nom offering = ["vāyavya"] ∧
    forms "ṛtu" .nom offering = ["ṛtavya"] ∧
    forms "pitṛ" .nom offering = ["pitrya"] ∧
    forms "uṣas" .nom offering = ["uṣasya"] := by decide

-- coverage: 4.2.32 | six_pair | Exactly the six further deity bases give both yat and cha in this offering model.
theorem six_pair (b : String) :
    select b .nom offering = [.yat, .cha] ↔ b ∈ six := by
  constructor
  · intro h
    have hy : .yat ∈ select b .nom offering := by simp [h]
    rcases ((recipient_yat b .nom .sacrificialRecipient).mp hy).2 with hf | hs
    · rw [four_single b hf] at h
      contradiction
    · exact hs
  · intro h
    simp [six] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

example : forms "dyāvāpṛthivī" .nom offering = ["dyāvāpṛthivya", "dyāvāpṛthivīya"] ∧
    forms "śunāsīra" .nom offering = ["śunāsīrya", "śunāsīrīya"] ∧
    forms "marutvat" .nom offering = ["marutvatya", "marutvatīya"] := by decide

example : forms "agnīṣoma" .nom offering = ["agnīṣomya", "agnīṣomīya"] ∧
    forms "vāstoṣpati" .nom offering = ["vāstoṣpatya", "vāstoṣpatīya"] ∧
    forms "gṛhamedha" .nom offering = ["gṛhamedhya", "gṛhamedhīya"] := by decide

end Panini.Batch.B073
