import Panini.RuleExact
import Panini.Batch.B098
import Panini.Batch.B099

/-!
# Counting, entitlement and travel in Aṣṭādhyāyī 5.1

The queries start with semantically connected constituents and the decision
to use a taddhita formation. Case is that of the support in the paraphrase.
A proposal names the actual suffix with its markers and records any special
change to the base at this step. Regular phonology, accent, gender and
inflection are external. In particular ṭhak and ṭhañ remain distinct.

These are local grants. General grants state the choice before a later
exception. A special provision with ca or vā includes the alternatives
retained by that provision. Independent vārttika extensions are excluded.
The chapter text cited throughout is
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/

For named bases, the Kāśikā on 5.1.20 extends the prescription to a
numeral-initial compound ending in the named base unless a luk has
already produced that base. The text gives dvi-pārāyaṇa under 5.1.72.
An input supplies the lexical member in citation form before junction.
A whole lexical item such as uttarapatha is itself a direct base. The
origin field concerns further composition around that item. A dvigu
is independently analyzed and its numeral supplied in citation form.
-/

namespace Panini.Certified.Measure

open Batch
open B099 (Vibhakti)

inductive Origin where
  | direct
  | numeral (first : String)
  | dvigu (first : String)
  | priorLuk
  | otherCompound
  deriving DecidableEq

def Origin.lookup : Origin → Bool
  | .direct | .numeral _ | .dvigu _ => true
  | _ => false

def Named (o : Origin) : Prop :=
  o = .direct ∨ (∃ n, o = .numeral n) ∨ (∃ n, o = .dvigu n)

theorem named_iff (o : Origin) : o.lookup = true ↔ Named o := by
  cases o <;> simp [Origin.lookup, Named]

/-- The first member of an unelided dvigu, when present. -/
def Origin.number : Origin → Option String
  | .dvigu n => some n
  | _ => none

def Dvigu (o : Origin) : Prop := ∃ n, o = .dvigu n

theorem dvigu_iff (o : Origin) : o.number.isSome = true ↔ Dvigu o := by
  cases o <;> simp [Origin.number, Dvigu]

theorem first_iff (o : Origin) (n : String) : o.number = some n ↔ o = .dvigu n := by
  cases o <;> simp [Origin.number]

/-! ## Classes and Brāhmaṇa texts

A measure reading has the nominative support in "that is its measure"
and the genitive relation to the object being measured. The type of
object and its use as a name are distinct from the linguistic register.
The affix ḍati is shown with the fixed stem of the nipātana. -/

inductive Object where
  | classGroup | brahmana | other
  deriving DecidableEq

inductive Sense where
  | measures (what : Object)
  | deserves (habitual : Bool)
  | conducts | entered | goes (habitual : Bool) | brought | other
  deriving DecidableEq

/-- ṭhak, ṭhañ, yat, ghan, cha, gha, khañ, ṣkan, ṇa, kan, añ, ḍaṇ, ḍati. -/
inductive Suffix where
  | thak | thanj | yat | ghan | cha | gha | khanj | skan | na
  | kan | anj | dan | dati | other
  deriving DecidableEq

inductive Step where
  | attach (suffix : Suffix)
  | substitute (newBase : String) (suffix : Suffix)
  | fixed (derivedStem : String) (suffix : Suffix)
  deriving DecidableEq

structure Query where
  base : String
  source : Vibhakti
  sense : Sense
  step : Step
  origin : Origin := .direct
  vedic : Bool := false
  naming : Bool := false

/-- The lexical rule generates proposals after checking the support.
The source case and sense are tested independently of the lexical search. -/
def test (k : Vibhakti) (s : Sense → Bool) (menu : Query → List Step) (q : Query) : Bool :=
  if q.source == k && s q.sense && q.origin.lookup then (menu q).contains q.step else false

def Scope (k : Vibhakti) (s : Sense → Prop) (p : Query → Prop) (q : Query) :=
  q.source = k ∧ s q.sense ∧ Named q.origin ∧ p q

theorem test_iff (k : Vibhakti) (s : Sense → Bool) (menu : Query → List Step) (q : Query) :
    test k s menu q = true ↔ q.source = k ∧ s q.sense = true ∧ Named q.origin ∧ q.step ∈ menu q := by
  simp [test, named_iff, and_assoc]

def grant (b : Bool) (xs : List Suffix) : List Step :=
  if b then xs.map Step.attach else []

theorem grant_iff {t : Step} {b : Bool} {xs : List Suffix} :
    t ∈ grant b xs ↔ b = true ∧ ∃ a ∈ xs, t = .attach a := by
  cases b <;> simp [grant,eq_comm]

def classMenu (q : Query) : List Step :=
  if q.origin == .direct && ["pañcan","daśan"].contains q.base then
    [.fixed (String.mk (q.base.toList.dropLast ++ ['t'])) .dati, .attach .kan]
  else []

def GroupResults (q : Query) : Prop :=
  (q.base = "pañcan" ∧ (q.step = .fixed "pañcat" .dati ∨ q.step = .attach .kan)) ∨
  (q.base = "daśan" ∧ (q.step = .fixed "daśat" .dati ∨ q.step = .attach .kan))


/-- Here the entire words are fixed by nipātana. The class may be of
inanimate objects too, unlike the narrower saṅgha (Nyāsa). -/
-- coverage: 5.1.60 | exactClasses | A group measured by five or ten may take kan or its corresponding fixed ḍati stem
-- reading: 5.1.60 | exactClasses | Kāśikā with the two whole-word nipātanas and the fallback in vā | Nominative measure reading, canonical numeral and object type, lexical structure and proposed operation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactClasses : RuleExact "5.1.60"
    (test .nom (· == .measures .classGroup) classMenu)
    (fun q => q.source = .nom ∧ q.sense = .measures .classGroup ∧
      q.origin = .direct ∧ GroupResults q) := by
  refine ⟨?_, ⟨{base := "pañcan",source := .nom,sense := .measures .classGroup,step := .fixed "pañcat" .dati},rfl⟩, ⟨{base := "daśan",source := .nom,sense := .measures .classGroup,step := .fixed "pañcat" .dati},rfl⟩⟩
  intro q
  by_cases h : q.origin = .direct
  · by_cases hf : q.base = "pañcan"
    · simp [test_iff,classMenu,GroupResults,h,hf,Named]
    by_cases ht : q.base = "daśan"
    · simp [test_iff,classMenu,GroupResults,h,ht,Named]
    · simp [test_iff,classMenu,GroupResults,h,hf,ht]
  · simp [test_iff,classMenu,h]

def sevenMenu (q : Query) := grant (q.vedic && q.base == "saptan") [.anj]

-- coverage: 5.1.61 | exactSeven | License añ on saptan as the measure of a group only in Vedic usage
-- reading: 5.1.61 | exactSeven | Kāśikā on the carried varga and measure readings, without the preceding optionality | Nominative measure reading, canonical numeral and object type, lexical structure and proposed operation, register | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactSeven : RuleExact "5.1.61" (test .nom (· == .measures .classGroup) sevenMenu)
    (Scope .nom (· = .measures .classGroup) fun q =>
      q.base = "saptan" ∧ q.vedic = true ∧ q.step = .attach .anj) := by
  refine ⟨?_, ⟨{base := "saptan",source := .nom,sense := .measures .classGroup,vedic := true,step := .attach .anj},rfl⟩, ⟨{base := "saptan",source := .nom,sense := .measures .classGroup,step := .attach .anj},rfl⟩⟩
  intro q
  simp [test_iff, Scope, sevenMenu, grant_iff, and_assoc, and_comm, and_left_comm]

def textMenu (q : Query) :=
  grant (q.naming && ["triṃśat","catvāriṃśat"].contains q.base) [.dan]

-- coverage: 5.1.62 | exactBrahmana | Thirty or forty as the measure of a named Brāhmaṇa text gives ḍaṇ irrespective of register
-- reading: 5.1.62 | exactBrahmana | Kāśikā on brāhmaṇe as denotatum, dropping varga and allowing usage outside Vedic speech | Nominative measure reading, canonical numeral and object type, lexical structure and proposed operation, naming use | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactBrahmana : RuleExact "5.1.62" (test .nom (· == .measures .brahmana) textMenu)
    (Scope .nom (· = .measures .brahmana) fun q =>
      (q.base = "triṃśat" ∨ q.base = "catvāriṃśat") ∧ q.naming = true ∧ q.step = .attach .dan) := by
  refine ⟨?_, ⟨{base := "triṃśat",source := .nom,sense := .measures .brahmana,naming := true,step := .attach .dan},rfl⟩, ⟨{base := "catvāriṃśat",source := .nom,sense := .measures .brahmana,vedic := true,step := .attach .dan},rfl⟩⟩
  intro q
  simp [test_iff, Scope, textMenu, grant_iff, and_assoc, and_comm, and_left_comm]


/-! ## Deserving

Chedādi and daṇḍādi use the complete lists in the cited Kāśikā
recension. For virāga the Siddhānta-kaumudī gives both vairāgika
and vairaṅgika. We return the changed base before the regular vṛddhi
of ṭhak. For śiraścheda the change applies with either suffix.
Neither change is asserted in the unextended paraphrase.
-/

def chedaMenu (q : Query) : List Step :=
  if B098.chedadi.contains q.base then
    .attach .thak :: (if q.base == "virāga" then [.substitute "viraṅga" .thak] else [])
  else []

def Cheda (w : String) : Prop :=
  w = "cheda" ∨ w = "bheda" ∨ w = "droha" ∨ w = "doha" ∨ w = "varta" ∨
  w = "karṣa" ∨ w = "saṃprayoga" ∨ w = "viprayoga" ∨ w = "preṣaṇa" ∨
  w = "saṃpraśna" ∨ w = "viprakarṣa" ∨ w = "virāga"

-- coverage: 5.1.64 | exactCheda | Chedādi requires habitual deserving for ṭhak, with an additional viraṅga substitution for virāga
-- reading: 5.1.64 | exactCheda | Kāśikā on the semantic nityam restriction with both gaṇasūtra outcomes in Siddhānta-kaumudī | Case, deserving sense with frequency, lexical member and source structure, proposed local operation | https://sanskritvidya.com/panini/5/1/64
theorem exactCheda : RuleExact "5.1.64" (test .acc (· == .deserves true) chedaMenu)
    (Scope .acc (· = .deserves true) fun q =>
      Cheda q.base ∧ (q.step = .attach .thak ∨
        q.base = "virāga" ∧ q.step = .substitute "viraṅga" .thak)) := by
  refine ⟨?_, ⟨⟨"virāga",.acc,.deserves true,.substitute "viraṅga" .thak,.direct,false,false⟩,rfl⟩,
    ⟨⟨"cheda",.acc,.deserves false,.attach .thak,.direct,false,false⟩,rfl⟩⟩
  intro q
  have h : B098.chedadi.contains q.base = true ↔ Cheda q.base := by
    simp [B098.chedadi,Cheda]
  by_cases hm : Cheda q.base <;> by_cases hv : q.base = "virāga" <;>
    simp [test_iff, Scope, chedaMenu, h, hm, hv, Cheda] <;> simp_all [Cheda]

def headMenu (q : Query) :=
  if q.base == "śiraścheda" then [Suffix.yat,.thak].map (Step.substitute "śīrṣaccheda") else []

-- coverage: 5.1.65 | exactHead | For habitual deserving of śiraścheda replace śiras by śīrṣa together with either yat or ṭhak
-- reading: 5.1.65 | exactHead | Kāśikā on the suffix-conditioned base substitution and ca preserving the inherited suffix | Case, deserving sense with frequency, lexical member and source structure, proposed local operation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactHead : RuleExact "5.1.65" (test .acc (· == .deserves true) headMenu)
    (Scope .acc (· = .deserves true) fun q =>
      q.base = "śiraścheda" ∧ (q.step = .substitute "śīrṣaccheda" .yat ∨
        q.step = .substitute "śīrṣaccheda" .thak)) := by
  refine ⟨?_, ⟨⟨"śiraścheda",.acc,.deserves true,.substitute "śīrṣaccheda" .yat,.direct,false,false⟩,rfl⟩,
    ⟨⟨"śiraścheda",.acc,.deserves true,.attach .thak,.direct,false,false⟩,rfl⟩⟩
  intro q
  by_cases h : q.base = "śiraścheda" <;> simp [test_iff, Scope, headMenu, h]

def deserves : Sense → Bool
  | .deserves _ => true
  | _ => false

def Worth (s : Sense) : Prop := ∃ habit, s = .deserves habit

theorem worth_iff (s : Sense) : deserves s = true ↔ Worth s := by
  cases s <;> simp [deserves, Worth]

def dandaMenu (q : Query) := grant (B098.dandadi.contains q.base) [.yat]

def Danda (w : String) : Prop :=
  w = "daṇḍa" ∨ w = "musala" ∨ w = "madhuparka" ∨ w = "kaśā" ∨
  w = "argha" ∨ w = "medhā" ∨ w = "megha" ∨ w = "yuga" ∨ w = "udaka" ∨
  w = "vadha" ∨ w = "guhā" ∨ w = "bhāga" ∨ w = "ibha"

-- coverage: 5.1.66 | exactDanda | Daṇḍādi takes yat in the deserving sense without requiring habituality
-- reading: 5.1.66 | exactDanda | Bālamanoramā on the short pinned reading with inherited yat, using the Kāśikā gaṇa | Case, deserving sense with frequency, lexical member and source structure, proposed local operation | https://sanskritvidya.com/panini/5/1/66
theorem exactDanda : RuleExact "5.1.66" (test .acc deserves dandaMenu)
    (Scope .acc Worth fun q => Danda q.base ∧ q.step = .attach .yat) := by
  refine ⟨?_, ⟨⟨"vadha",.acc,.deserves false,.attach .yat,.direct,false,false⟩,rfl⟩,
    ⟨⟨"vadha",.acc,.deserves true,.attach .thak,.direct,false,false⟩,rfl⟩⟩
  intro q
  simp [test_iff, Scope, worth_iff, dandaMenu, grant_iff, Danda, B098.dandadi]

/-- A Vedic grant to a prātipadika as such. There is no last-member
test here. Later special prescriptions are independent queries. -/
def vedicYat (q : Query) :=
  if q.vedic && q.source == .acc && deserves q.sense then
    [Step.attach .yat].contains q.step else false

-- coverage: 5.1.67 | exactVedic | Yat for Vedic deserving on an unrestricted nominal base irrespective of frequency
-- reading: 5.1.67 | exactVedic | Kāśikā on prātipadikamātra, under the short reading with yat carried from 5.1.65 | Case, register and sense in the paraphrase, arbitrary nominal structure and proposed step | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactVedic : RuleExact "5.1.67" vedicYat
    (fun q => q.vedic = true ∧ q.source = .acc ∧ Worth q.sense ∧ q.step = .attach .yat) := by
  refine ⟨?_, ⟨⟨"yūpa",.acc,.deserves false,.attach .yat,.direct,true,false⟩,rfl⟩,
    ⟨⟨"yūpa",.acc,.deserves false,.attach .yat,.direct,false,false⟩,rfl⟩⟩
  intro q
  simp [vedicYat, worth_iff, and_assoc]


/-- The alternatives here are cumulative even with more than one
lexical input. Pātra includes both its measure and nonmeasure uses.
For sthālībila the relevant desert is suitability, e.g. for cooking. -/
def alternatives (names : List String) (extra : Suffix) (q : Query) :=
  grant (names.contains q.base) [extra, .yat]

theorem alternatives_iff (ws : List String) (a : Suffix) (q : Query) :
    test .acc deserves (alternatives ws a) q = true ↔
      q.source = .acc ∧ Worth q.sense ∧ Named q.origin ∧
      q.base ∈ ws ∧ (q.step = .attach a ∨ q.step = .attach .yat) := by
  simp [test_iff, worth_iff, alternatives, grant_iff, or_and_right, exists_or]

-- coverage: 5.1.68 | exactVessel | In deserving, pātra takes either ghan or yat even when it denotes a unit of measure
-- reading: 5.1.68 | exactVessel | Kāśikā on the two uses of pātra and cumulative ca, outside the Vedic restriction | Case, deserving sense with frequency, lexical member and source structure, proposed local operation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactVessel : RuleExact "5.1.68" (test .acc deserves (alternatives ["pātra"] .ghan))
    (Scope .acc Worth fun q =>
      q.base = "pātra" ∧ (q.step = .attach .ghan ∨ q.step = .attach .yat)) := by
  refine ⟨?_, ⟨⟨"pātra",.acc,.deserves false,.attach .ghan,.direct,false,false⟩,rfl⟩,
    ⟨⟨"pātra",.acc,.deserves false,.attach .gha,.direct,false,false⟩,rfl⟩⟩
  intro q
  simp [alternatives_iff,Scope]

-- coverage: 5.1.69 | exactFee | Kaḍaṅkara and dakṣiṇā each permit both cha and yat in the deserving reading
-- reading: 5.1.69 | exactFee | Kāśikā against pairwise alignment, with no restriction of either choice to a single word | Case, deserving sense with frequency, lexical member and source structure, proposed local operation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactFee : RuleExact "5.1.69"
    (test .acc deserves (alternatives ["kaḍaṅkara","dakṣiṇā"] .cha))
    (Scope .acc Worth fun q =>
      (q.base = "kaḍaṅkara" ∨ q.base = "dakṣiṇā") ∧
      (q.step = .attach .cha ∨ q.step = .attach .yat)) := by
  refine ⟨?_, ⟨⟨"dakṣiṇā",.acc,.deserves false,.attach .cha,.direct,false,false⟩,rfl⟩,
    ⟨⟨"kaḍaṅkara",.acc,.deserves false,.attach .ghan,.direct,false,false⟩,rfl⟩⟩
  intro q
  simp [alternatives_iff,Scope]

-- coverage: 5.1.70 | exactPot | Deserving or being suited to sthālībila licenses both cha and yat
-- reading: 5.1.70 | exactPot | Kāśikā with both preceding choices carried forward, as in the rice fit for cooking | Case, deserving sense with frequency, lexical member and source structure, proposed local operation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactPot : RuleExact "5.1.70" (test .acc deserves (alternatives ["sthālībila"] .cha))
    (Scope .acc Worth fun q =>
      q.base = "sthālībila" ∧ (q.step = .attach .cha ∨ q.step = .attach .yat)) := by
  refine ⟨?_, ⟨⟨"sthālībila",.acc,.deserves false,.attach .yat,.direct,false,false⟩,rfl⟩,
    ⟨⟨"sthālībila",.nom,.deserves false,.attach .yat,.direct,false,false⟩,rfl⟩⟩
  intro q
  simp [alternatives_iff,Scope]

/-- Here the order *does* determine a pairing. The reference relation
expands the two cases, independently of the parallel-list algorithm. -/
def paired (q : Query) : List Step :=
  let pairs := ["yajña","ṛtvij"].zip [Suffix.gha,.khanj]
  (pairs.filter (fun p => p.1 == q.base)).map (fun p => .attach p.2)

-- coverage: 5.1.71 | exactPriest | Pair yajña with gha and ṛtvij with khañ in the deserving reading
-- reading: 5.1.71 | exactPriest | Kāśikā on ordered application, excluding the separate supplement about deserving their work | Case, deserving sense with frequency, lexical member and source structure, proposed local operation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactPriest : RuleExact "5.1.71" (test .acc deserves paired)
    (Scope .acc Worth fun q =>
      (q.base = "yajña" ∧ q.step = .attach .gha) ∨
      (q.base = "ṛtvij" ∧ q.step = .attach .khanj)) := by
  refine ⟨?_, ⟨⟨"yajña",.acc,.deserves true,.attach .gha,.direct,false,false⟩,rfl⟩,
    ⟨⟨"ṛtvij",.acc,.deserves true,.attach .gha,.direct,false,false⟩,rfl⟩⟩
  intro q
  have h : ["yajña","ṛtvij"].zip [Suffix.gha,.khanj] =
      [("yajña",.gha),("ṛtvij",.khanj)] := rfl
  simp only [test_iff, Scope, paired, worth_iff, h, List.mem_map, List.mem_filter]
  simp only [List.mem_cons, List.not_mem_nil, or_false, or_and_right, exists_or,
    and_assoc, beq_iff_eq, exists_eq_left]
  simp [eq_comm]


/-! ## Undertakings and journeys

After 5.1.71 the general suffix of 5.1.18 is ṭhañ. Conducting
pārāyaṇa means studying the text through, turāyaṇa concerns the
sacrificial course, cāndrāyaṇa the observance. The instrumental of
uttarapatha names the route, even when the meaning is going.
-/

def goes : Sense → Bool
  | .goes _ => true
  | _ => false

def Going (s : Sense) : Prop := s = .goes false ∨ s = .goes true

theorem going_iff (s : Sense) : goes s = true ↔ Going s := by
  cases s with
  | goes b => cases b <;> simp [goes, Going]
  | _ => simp [goes, Going]

def regular (words : List String) (q : Query) :=
  grant (words.contains q.base) [.thanj]

theorem regular_iff (words : List String) (q : Query) :
    q.step ∈ regular words q ↔ q.base ∈ words ∧ q.step = .attach .thanj := by
  simp [regular,grant_iff]

-- coverage: 5.1.72 | exactUndertaking | Conducting pārāyaṇa, turāyaṇa or cāndrāyaṇa takes ṭhañ on the accusative support
-- reading: 5.1.72 | exactUndertaking | Kāśikā with the numeral extension exemplified on 5.1.20 and ṭhañ resumed | Lexical base with numeral-compound analysis, support case, paraphrase and proposed operation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactUndertaking : RuleExact "5.1.72"
    (test .acc (· == .conducts) (regular ["pārāyaṇa","turāyaṇa","cāndrāyaṇa"]))
    (Scope .acc (· = .conducts) fun q =>
      (q.base = "pārāyaṇa" ∨ q.base = "turāyaṇa" ∨ q.base = "cāndrāyaṇa") ∧
        q.step = .attach .thanj) := by
  refine ⟨?_, ⟨⟨"pārāyaṇa",.acc,.conducts,.attach .thanj,.numeral "dvi",false,false⟩,rfl⟩,
    ⟨⟨"pārāyaṇa",.acc,.conducts,.attach .thanj,.priorLuk,false,false⟩,rfl⟩⟩
  intro q
  simp [test_iff, Scope, regular_iff]

-- coverage: 5.1.73 | exactDoubt | Ṭhañ on accusative saṃśaya for what has entered a state of doubt
-- reading: 5.1.73 | exactDoubt | Kāśikā on āpanna as prāpta, with the accusative support retained | Lexical base with numeral-compound analysis, support case, paraphrase and proposed operation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactDoubt : RuleExact "5.1.73" (test .acc (· == .entered) (regular ["saṃśaya"]))
    (Scope .acc (· = .entered) fun q => q.base = "saṃśaya" ∧ q.step = .attach .thanj) := by
  refine ⟨?_, ⟨⟨"saṃśaya",.acc,.entered,.attach .thanj,.direct,false,false⟩,rfl⟩,
    ⟨⟨"saṃśaya",.instr,.entered,.attach .thanj,.direct,false,false⟩,rfl⟩⟩
  intro q
  simp [test_iff, Scope, regular_iff]

-- coverage: 5.1.74 | exactDistance | Traveling the distance expressed by accusative yojana gives ṭhañ
-- reading: 5.1.74 | exactDistance | Kāśikā on the named unit without the separate hundred-unit supplements | Lexical base with numeral-compound analysis, support case, paraphrase and proposed operation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactDistance : RuleExact "5.1.74" (test .acc goes (regular ["yojana"]))
    (Scope .acc Going fun q => q.base = "yojana" ∧ q.step = .attach .thanj) := by
  refine ⟨?_, ⟨⟨"yojana",.acc,.goes false,.attach .thanj,.direct,false,false⟩,rfl⟩,
    ⟨⟨"yojanaśata",.acc,.goes false,.attach .thanj,.direct,false,false⟩,rfl⟩⟩
  intro q
  simp [test_iff, Scope, regular_iff, going_iff]

/-- The habituality contrast on pathin is resolved here for both
queries, as in the Kāśikā's contrast of pathika with pāntha. -/
def path (q : Query) : List Step :=
  if q.base == "pathin" then
    if q.sense == .goes true then [.substitute "pantha" .na] else [.attach .skan]
  else []

def travel (habit : Bool) (q : Query) :=
  test .acc goes path q && (q.sense == .goes true) == habit

theorem travel_iff (h : Bool) (q : Query) :
    travel h q = true ↔ Scope .acc (· = .goes h) (fun x =>
      x.base = "pathin" ∧ x.step = if h then .substitute "pantha" .na else .attach .skan) q := by
  by_cases hw : q.base = "pathin" <;> cases h <;> cases hs : q.sense <;>
    simp [travel, test_iff, Scope, hs, goes, path, hw] <;> rename_i b <;>
    cases b <;> simp

-- coverage: 5.1.75 | exactPath | Going on the road takes ṣkan on accusative pathin outside the habitual exception
-- reading: 5.1.75 | exactPath | Kāśikā on 5.1.75 read together with the contrasting pathika at 5.1.76 | Lexical base with numeral-compound analysis, support case, paraphrase and proposed operation, habituality | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactPath : RuleExact "5.1.75" (travel false)
    (Scope .acc (· = .goes false) fun q => q.base = "pathin" ∧ q.step = .attach .skan) := by
  exact ⟨travel_iff false, ⟨⟨"pathin",.acc,.goes false,.attach .skan,.direct,false,false⟩,rfl⟩,
    ⟨⟨"pathin",.acc,.goes true,.attach .skan,.direct,false,false⟩,rfl⟩⟩

-- coverage: 5.1.76 | exactHabit | Habitual travel requires the pantha substitution for pathin and the suffix ṇa together
-- reading: 5.1.76 | exactHabit | Kāśikā on nityam as a semantic condition on travel | Lexical base with numeral-compound analysis, support case, paraphrase and proposed operation, habituality | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactHabit : RuleExact "5.1.76" (travel true)
    (Scope .acc (· = .goes true) fun q =>
      q.base = "pathin" ∧ q.step = .substitute "pantha" .na) := by
  exact ⟨travel_iff true, ⟨⟨"pathin",.acc,.goes true,.substitute "pantha" .na,.direct,false,false⟩,rfl⟩,
    ⟨⟨"pathin",.acc,.goes true,.attach .na,.direct,false,false⟩,rfl⟩⟩

-- coverage: 5.1.77 | exactNorth | Instrumental uttarapatha takes ṭhañ for both traveling by and being brought by that route
-- reading: 5.1.77 | exactNorth | Kāśikā on ca adding travel under the same instrumental, without supplementary routes | Lexical base with numeral-compound analysis, support case, paraphrase and proposed operation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactNorth : RuleExact "5.1.77"
    (test .instr (fun s => goes s || s == .brought) (regular ["uttarapatha"]))
    (Scope .instr (fun s => s = .brought ∨ Going s) fun q =>
      q.base = "uttarapatha" ∧ q.step = .attach .thanj) := by
  refine ⟨?_, ⟨⟨"uttarapatha",.instr,.goes true,.attach .thanj,.direct,false,false⟩,rfl⟩,
    ⟨⟨"uttarapatha",.acc,.goes true,.attach .thanj,.direct,false,false⟩,rfl⟩⟩
  intro q
  simp [test_iff, Scope, regular_iff, going_iff, or_comm]

end Panini.Certified.Measure
