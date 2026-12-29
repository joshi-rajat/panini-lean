import Panini.RuleExact
import Panini.Batch.B126

/-!
# The sources of ṇ in 8.4

The reading throughout is the [Kāśikā on 8.4](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/).
Numbers follow the pinned text. Each question concerns **one proposed
source** and one following site in the string entering the operation.
The entire span, from the trigger through the target inclusive, must be
returned. Other material is untouched. A mandatory grant changes n, a
prohibition actively keeps it, an option authorizes both, and a clause
with no jurisdiction licenses neither.

Contributions are local, prior to narrower prescriptions and independent
prohibitions, unless interactions are explicitly indicated. In particular
the final n prohibition at 37 and the kṣubhnādi list at 39 are separate.
We include 38's intervention filter already, since this makes āṅ at 2
meaningful. Our readings use analysed segments and constituent histories
including aṭ, num, underlying lexical entries and word boundaries.
The input distinguishes a nasal sign from pronounced consonants. We
project away accent and vowel nasality throughout.
-/
namespace Panini.Certified.ClusterChanges

open Batch.B126 (Phone)

inductive Letter where
  | plain (p : Phone)
  | pluta (base : Sound)
  | anusvara
  | other
  deriving DecidableEq

def lit (sym : Sound) := Letter.plain (.p sym)

def base : Letter → Option Sound
  | .plain p => some p.radical
  | .pluta sym => some sym
  | _ => none

def vowel (x : Letter) := (base x).any (decode .a 4).contains
def Vowel (x : Letter) :=
  ∃ sym ∈ [Sound.a,.i,.u,.«ṛ»,.«ḷ»,.e,.o,.ai,.au], base x = some sym

theorem vowel_iff (x : Letter) : vowel x = true ↔ Vowel x := by
  have h : decode .a 4 = [.a,.i,.u,.«ṛ»,.«ḷ»,.e,.o,.ai,.au] := by decide
  unfold vowel Vowel
  cases base x <;> simp [h]

def ku : List Sound := [.k,.kh,.g,.gh,.«ṅ»]
def pu : List Sound := [.p,.ph,.b,.bh,.m]

def through (x : Letter) :=
  x == .anusvara || (base x).any (decode .a 5 ++ ku ++ pu).contains

def Pass (x : Letter) :=
  x = .anusvara ∨ Vowel x ∨
    ∃ sym ∈ [Sound.h,.y,.v,.r,.k,.kh,.g,.gh,.«ṅ»,.p,.ph,.b,.bh,.m], base x = some sym

theorem through_iff (x : Letter) : through x = true ↔ Pass x := by
  have h : decode .a 5 = [.a,.i,.u,.«ṛ»,.«ḷ»,.e,.o,.ai,.au,.h,.y,.v,.r] := by decide
  unfold through Pass Vowel
  cases base x <;> simp [h,ku,pu,or_assoc]

/-- A segment of an adjacent constituent, independently intervening āṅ,
a pada inside the taddhita exception to 38, or another intervening pada.
An ordinary long ā as a segment is distinct from a whole word āṅ. -/
inductive Unit where
  | segment (x : Letter)
  | ang
  | taddhita (xs : List Letter)
  | pada (xs : List Letter)
  deriving DecidableEq

def Unit.spell : Unit → List Letter
  | .segment x => [x]
  | .ang => [.plain .aa]
  | .taddhita xs | .pada xs => xs

def Unit.clear : Unit → Bool
  | .pada _ => false
  | u => u.spell.all through

def Transparent (u : Unit) :=
  (∀ xs, u ≠ .pada xs) ∧ ∀ x ∈ u.spell, Pass x

theorem clear_iff (u : Unit) : u.clear = true ↔ Transparent u := by
  cases u <;> simp [Unit.clear,Transparent,List.all_eq_true,through_iff]

structure Span where
  src : Letter
  gap : List Unit := []
  target : Letter := lit .n
  connected : Bool := true
  out : List Letter

def Span.emit (w : Span) (sym : Sound) :=
  w.src :: (w.gap.flatMap Unit.spell ++ [lit sym])

/-- The short and long vocalic r are included under the r-śruti reading
explained at 1. It is the r sound which licenses this extension. -/
def cause (x : Letter) := (base x).any [Sound.r,.«ṣ»,.«ṛ»].contains

def Cause (x : Letter) :=
  base x = some .r ∨ base x = some .«ṣ» ∨ base x = some .«ṛ»

def soundPath (w : Span) :=
  w.connected && cause w.src && w.gap.all Unit.clear && w.target == lit .n

def Path (w : Span) :=
  w.connected = true ∧ Cause w.src ∧ (∀ u ∈ w.gap, Transparent u) ∧ w.target = lit .n

theorem sound_iff (w : Span) : soundPath w = true ↔ Path w := by
  unfold soundPath Path cause Cause
  cases base w.src <;> simp [List.all_eq_true,clear_iff,and_assoc]

inductive Mode where | required | optional | forbidden

def candidates : Mode → List Sound
  | .required => [.«ṇ»]
  | .optional => [.n,.«ṇ»]
  | .forbidden => [.n]

def run (w : Span) (b : Bool) (m : Mode := .required) :=
  soundPath w && b && ((candidates m).map w.emit).contains w.out

def Changes (w : Span) := w.out = [w.src] ++ w.gap.flatMap Unit.spell ++ [lit .«ṇ»]
def Keeps (w : Span) := w.out = [w.src] ++ w.gap.flatMap Unit.spell ++ [w.target]
def EitherForm (w : Span) := Keeps w ∨ Changes w

theorem run_required (w : Span) (b : Bool) :
    run w b = true ↔ Path w ∧ b = true ∧ Changes w := by
  simp [run,sound_iff,candidates,Span.emit,Changes,and_assoc]

theorem run_optional (w : Span) (b : Bool) :
    run w b .optional = true ↔ Path w ∧ b = true ∧ EitherForm w := by
  by_cases h : w.target = lit .n <;>
    simp [run,sound_iff,candidates,Span.emit,EitherForm,Changes,Keeps,Path,h,and_assoc]

theorem run_forbidden (w : Span) (b : Bool) :
    run w b .forbidden = true ↔ Path w ∧ b = true ∧ Keeps w := by
  by_cases h : w.target = lit .n <;>
    simp [run,sound_iff,candidates,Span.emit,Keeps,Path,h,and_assoc]

/-- A convenience constructor for examples. The sūtra tests themselves
check both endpoints and every intervening position. -/
def propose (src : Letter) (gap : List Letter) (result : Sound := .«ṇ») : Span :=
  {src,gap := gap.map Unit.segment,out := src :: (gap ++ [lit result])}

structure Local where
  w : Span
  sourceWord : Nat
  targetWord : Nat

def adjacent (q : Local) :=
  run q.w (q.sourceWord == q.targetWord && q.w.gap.isEmpty)

def AdjacentSpec (q : Local) :=
  q.w.connected = true ∧ Cause q.w.src ∧ q.w.target = lit .n ∧
    q.sourceWord = q.targetWord ∧ q.w.gap = [] ∧ q.w.out = [q.w.src,lit .«ṇ»]

-- coverage: 8.4.1 | exactAdjacent | Replace dental n immediately after r, ṣ or a vocalic r in the same pada in saṃhitā.
-- reading: 8.4.1 | exactAdjacent | Kāśikā r-śruti interpretation including ṛ vowels, before the intervention extension and separate prohibitions. | Source and target pada identities at the local analysis, sounds and proposed span. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
theorem exactAdjacent : RuleExact "8.4.1" adjacent AdjacentSpec := by
  refine ⟨?_,⟨⟨propose (lit .«ṣ») [],1,1⟩,by decide⟩,
    ⟨⟨propose (lit .r) [],1,2⟩,by decide⟩⟩
  intro q
  by_cases h : q.w.gap = [] <;>
    simp [adjacent,run_required,AdjacentSpec,Path,Changes,h,and_assoc]

def separated (q : Local) :=
  run q.w (q.sourceWord == q.targetWord && !q.w.gap.isEmpty)

def SeparatedSpec (q : Local) :=
  Path q.w ∧ q.sourceWord = q.targetWord ∧ q.w.gap ≠ [] ∧ Changes q.w

-- coverage: 8.4.2 | exactSeparated | Extend ṇ to every nonempty combination of aṭ, ku, pu, āṅ and pronounced anusvāra as interveners.
-- reading: 8.4.2 | exactSeparated | Kāśikā num denoting audible anusvāra regardless of derivation and āṅ overriding 38, including the taddhita supplement to 38. | Same-pada identities, full segment and intervening pada history, including āṅ and taddhita status, and proposed output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
theorem exactSeparated : RuleExact "8.4.2" separated SeparatedSpec := by
  refine ⟨?_,⟨⟨propose (lit .«ṛ») [.anusvara,lit .h,lit .a],0,0⟩,by decide⟩,
    ⟨⟨propose (lit .r) [lit .e,lit .n,lit .v,lit .a],0,0⟩,by decide⟩⟩
  intro q
  simp [separated,SeparatedSpec,run_required,and_assoc]

theorem ang_contrast :
    Unit.clear .ang = true ∧ Unit.clear (.pada [.plain .aa]) = false ∧
    Unit.clear (.taddhita [lit .g,lit .o]) = true := by decide


/-!
## Compound boundaries

Here and below an individual grant can specify a different domain for
the source and target, **replacing** the same-pada condition. We follow
the prescription reading at 3, with its g test on the intervening
string, before the restriction for vana. The lexical keys at 4 are
those in the Kāśikā including the lengthened first members. "agra"
identifies the lexical source of agre with retained locative. The
explicit puragā grant applies even though the general 3 test for g fails.

For 6 we follow the first Nyāsa reading. The option concerns non-names,
the ten specific entries at 5 have priority, and the two- or three-vowel
test and irikādi exclusion apply. The input herb class is the traditional
plant class ending at ripening of fruit. Trees include both vanaspati
and vṛkṣa. The open lexical classes are provided by the lexicon.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.3.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.4.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.5.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.6.htm
-/
inductive Position where
  | second | stemEnd | num | inflection | other
  deriving DecidableEq
inductive Plant where | herb | tree | other
  deriving DecidableEq
inductive Reference where | country | peopleOfCountry | other
  deriving DecidableEq
inductive Pana where | beverage | drinking | instrument | other
  deriving DecidableEq

structure Compound where
  w : Span
  inFirst : Bool := true
  target : Position := .second
  first : String := ""
  second : String := ""
  name : Bool := false
  firstForm : List Letter := []
  secondForm : List Letter := []
  plant : Plant := .other
  irikadi : Bool := false
  yuvadi : Bool := false
  loaded : Bool := false
  place : Reference := .other
  pana : Pana := .other

def members (q : Compound) :=
  q.inFirst && [Position.second,.stemEnd].contains q.target

def Members (q : Compound) :=
  q.inFirst = true ∧ (q.target = .second ∨ q.target = .stemEnd)

theorem members_iff (q : Compound) : members q = true ↔ Members q := by
  simp [members,Members]

def names (q : Compound) :=
  run q.w (members q && q.name && !(q.w.gap.flatMap Unit.spell).contains (lit .g))

def NameSpec (q : Compound) :=
  Path q.w ∧ Members q ∧ q.name = true ∧
  (∀ u ∈ q.w.gap, lit .g ∉ u.spell) ∧ Changes q.w

private def khara : Compound :=
  {w := propose (lit .r) [lit .a],first := "khara",second := "nas",name := true}

-- coverage: 8.4.3 | exactNames | Extend ṇ from a first member into a second in names with no g between source and target.
-- reading: 8.4.3 | exactNames | Kāśikā prescription reading of pūrvapadāt with agas as no intervening g, before vana restrictions. | Position of each endpoint in the compound, onomastic use, interveners and proposed span. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
theorem exactNames : RuleExact "8.4.3" names NameSpec := by
  refine ⟨?_,⟨khara,by decide⟩,
    ⟨{khara with
      w := propose (lit .«ṛ») [lit .g,lit .a,lit .y,lit .a],
      first := "ṛc",second := "ayana"},by decide⟩⟩
  intro q
  simp [names,NameSpec,run_required,members_iff,← Bool.not_eq_true,
    List.mem_flatMap,and_assoc]

def six (s : String) :=
  ["puragā","miśrakā","sidhrakā","śārikā","koṭarā","agra"].contains s

def Six (s : String) := s = "puragā" ∨ s = "miśrakā" ∨ s = "sidhrakā" ∨
  s = "śārikā" ∨ s = "koṭarā" ∨ s = "agra"

def ten (s : String) :=
  ["pra","nir","antar","śara","ikṣu","plakṣa","āmra","kārṣya","khadira","pīyūkṣā"].contains s

def Ten (s : String) :=
  s = "pra" ∨ s = "nir" ∨ s = "antar" ∨ s = "śara" ∨ s = "ikṣu" ∨
  s = "plakṣa" ∨ s = "āmra" ∨ s = "kārṣya" ∨ s = "khadira" ∨ s = "pīyūkṣā"

theorem six_iff (s : String) : six s = true ↔ Six s := by simp [six,Six]
theorem ten_iff (s : String) : ten s = true ↔ Ten s := by simp [ten,Ten]

def forest (q : Compound) := members q && q.second == "vana"
def Forest (q : Compound) := Members q ∧ q.second = "vana"

theorem forest_iff (q : Compound) : forest q = true ↔ Forest q := by
  simp [forest,Forest,members_iff]

def forestLimit (q : Compound) :=
  run q.w (forest q && q.name) (if six q.first then .required else .forbidden)

def ForestLimitSpec (q : Compound) :=
  Path q.w ∧ Forest q ∧ q.name = true ∧
    ((Six q.first ∧ Changes q.w) ∨ (¬Six q.first ∧ Keeps q.w))

private def puraga : Compound :=
  {w := propose (lit .r) [lit .a,lit .g,.plain .aa,lit .v,lit .a],
    first := "puragā", second := "vana",name := true}

-- coverage: 8.4.4 | exactForestLimit | Restrict named vana compounds to the six prescribed first elements and retain dental n for the rest at this step.
-- reading: 8.4.4 | exactForestLimit | Kāśikā niyama enforcing the explicit puragā list before the next extension, with agra for agre. | Cited first member after any prescribed lengthening, second member, name status and phonological route. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
theorem exactForestLimit : RuleExact "8.4.4" forestLimit ForestLimitSpec := by
  refine ⟨?_,⟨puraga,by decide⟩,
    ⟨{puraga with first := "kubera",w := propose (lit .r) [lit .a,lit .v,lit .a]},by decide⟩⟩
  intro q
  by_cases h : Six q.first <;>
    simp [forestLimit,ForestLimitSpec,six_iff,forest_iff,h,run_required,run_forbidden,and_assoc]

def forestTen (q : Compound) := run q.w (forest q && ten q.first)
def ForestTenSpec (q : Compound) :=
  Path q.w ∧ Forest q ∧ Ten q.first ∧ Changes q.w

private def sara : Compound :=
  {w := propose (lit .r) [lit .a,lit .v,lit .a],first := "śara",second := "vana",plant := .herb}

-- coverage: 8.4.5 | exactForestTen | Require ṇ in vana after ten additional members whether or not the compound is a name.
-- reading: 8.4.5 | exactForestTen | Kāśikā with both uses from api and the Nyāsa priority over the following general plant option. | Normalized first-member identity, compound positions and sounds entering the change. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
theorem exactForestTen : RuleExact "8.4.5" forestTen ForestTenSpec := by
  refine ⟨?_,⟨sara,by decide⟩,⟨puraga,by decide⟩⟩
  intro q
  simp [forestTen,ForestTenSpec,run_required,forest_iff,ten_iff,and_assoc]

def syllables (xs : List Letter) := xs.countP vowel
def nuclei (xs : List Letter) := xs.filter vowel

theorem count_eq (xs : List Letter) : syllables xs = (nuclei xs).length := by
  simp [syllables,nuclei,List.countP_eq_length_filter]

def plantForest (q : Compound) :=
  run q.w (forest q && !q.name && !ten q.first && !q.irikadi &&
    [Plant.herb,.tree].contains q.plant && [2,3].contains (syllables q.firstForm)) .optional

def PlantSpec (q : Compound) :=
  Path q.w ∧ Forest q ∧ q.name = false ∧ ¬ Ten q.first ∧ q.irikadi = false ∧
    (q.plant = .herb ∨ q.plant = .tree) ∧
    ((nuclei q.firstForm).length = 2 ∨ (nuclei q.firstForm).length = 3) ∧ EitherForm q.w

private def durva : Compound :=
  {w := propose (lit .r) [lit .v,.plain .aa,lit .v,lit .a] .n,
    first := "dūrvā",firstForm := [lit .d,.plain .uu,lit .r,lit .v,.plain .aa],
    second := "vana",plant := .herb}

-- coverage: 8.4.6 | exactPlant | Permit either n or ṇ in non-name vana compounds after two- or three-syllable herb and tree terms, with both exclusions.
-- reading: 8.4.6 | exactPlant | Nyāsa first reading for non-names with irikādi excluded and the ten of 5 mandatory instead. | Botanical denotation, lexical irikādi membership, whole first-member form, name status and contact. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.6.htm
theorem exactPlant : RuleExact "8.4.6" plantForest PlantSpec := by
  refine ⟨?_,⟨durva,by decide⟩,⟨{durva with name := true},by decide⟩⟩
  intro q
  simp [plantForest,PlantSpec,run_optional,forest_iff,← Bool.not_eq_true,
    ten_iff,count_eq,and_assoc]

theorem mandatory_beats_option (q : Compound) (h : forestTen q = true) :
    plantForest q = false := by
  have t := ((run_required _ _).mp h).2.1
  have ht := (Bool.and_eq_true _ _).mp t
  simp [plantForest,ht.2,run]


/-!
## The day form, vehicle, drink and the three inflectional positions

For 7 the first form is the one *before* vowel coalescence. In pūrvāhṇa
the preceding member was pūrva, whose final vowel was short. The second
lexeme must be the a-final ahna from 5.4.88. This is not the zero-grade
of ahan followed by the feminine ending in dīrghāhnī.

The position stemEnd means final at the stage of the second-member
nominal base, excluding the end of a larger suffix applied to the entire
compound. A num augment belonging to the whole has its own position.
The vowels and velars at 12–13 are counted in the second-member body
before outer inflection. We use the yuvādi lexical exclusion recorded
at 11 and distinguish the preliminary option from the two narrower
obligatory results.
-/

def day (q : Compound) :=
  run q.w (members q && q.second == "ahna" && q.firstForm.getLast? == some (lit .a))

def DaySpec (q : Compound) :=
  Path q.w ∧ Members q ∧ q.second = "ahna" ∧
  (∃ pre, q.firstForm = pre ++ [lit .a]) ∧ Changes q.w

private def previousDay : Compound :=
  {w := propose (lit .r) [lit .v,.plain .aa,lit .h],
    first := "pūrva",firstForm := [lit .p,.plain .uu,lit .r,lit .v,lit .a],second := "ahna"}

-- coverage: 8.4.7 | exactDay | Retroflex the n of a-final ahna when the preceding member ended in short a before coalescence.
-- reading: 8.4.7 | exactDay | Kāśikā ahna from 5.4.88, excluding the ahan reduction. Nyāsa confirms the short quantity. | Second-member derivation, original first form, compound positions and current sound path. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
theorem exactDay : RuleExact "8.4.7" day DaySpec := by
  refine ⟨?_,⟨previousDay,by decide⟩,⟨{previousDay with second := "ahan"},by decide⟩⟩
  intro q
  simp [day,DaySpec,run_required,members_iff,List.getLast?_eq_some_iff,and_assoc]

def vehicle (q : Compound) := run q.w (members q && q.second == "vāhana" && q.loaded)
def VehicleSpec (q : Compound) :=
  Path q.w ∧ Members q ∧ q.second = "vāhana" ∧ q.loaded = true ∧ Changes q.w

private def cart : Compound :=
  {w := propose (lit .«ṣ») [lit .u,lit .v,.plain .aa,lit .h,lit .a],
    first := "ikṣu",second := "vāhana",loaded := true}

-- coverage: 8.4.8 | exactVehicle | Require ṇ of vāhana when the first member denotes the load carried by the vehicle.
-- reading: 8.4.8 | exactVehicle | Kāśikā āhita as the thing placed upon and transported, excluding mere ownership. | Meaning of the preceding member relative to the vehicle and the analysed sound span. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
theorem exactVehicle : RuleExact "8.4.8" vehicle VehicleSpec := by
  refine ⟨?_,⟨cart,by decide⟩,⟨{cart with loaded := false},by decide⟩⟩
  intro q
  simp [vehicle,VehicleSpec,run_required,members_iff,and_assoc]

def country (q : Compound) :=
  run q.w (members q && q.second == "pāna" && q.pana == .beverage &&
    [Reference.country,.peopleOfCountry].contains q.place)

def CountrySpec (q : Compound) :=
  Path q.w ∧ Members q ∧ q.second = "pāna" ∧ q.pana = .beverage ∧
    (q.place = .country ∨ q.place = .peopleOfCountry) ∧ Changes q.w

def action (q : Compound) :=
  run q.w (members q && q.second == "pāna" &&
    [Pana.drinking,.instrument].contains q.pana) .optional

def ActionSpec (q : Compound) :=
  Path q.w ∧ Members q ∧ q.second = "pāna" ∧
    (q.pana = .drinking ∨ q.pana = .instrument) ∧ EitherForm q.w

private def milk : Compound :=
  {w := propose (lit .r) [lit .a,lit .p,.plain .aa],
    first := "kṣīra",second := "pāna",place := .peopleOfCountry,pana := .beverage}

-- coverage: 8.4.9 | exactCountry | Require ṇ in beverage pāna denoting a region directly or through its inhabitants.
-- reading: 8.4.9 | exactCountry | Kāśikā drinking object with karman lyuṭ and indirect regional designation via the people. | Meaning of pāna, regional or ethnographic reference, compound boundary and actual sounds. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
theorem exactCountry : RuleExact "8.4.9" country CountrySpec := by
  refine ⟨?_,⟨milk,by decide⟩,⟨{milk with place := .other},by decide⟩⟩
  intro q
  simp [country,CountrySpec,run_required,members_iff,and_assoc]

-- coverage: 8.4.10 | exactAction | Permit n and ṇ in pāna for the act of drinking or its instrument.
-- reading: 8.4.10 | exactAction | Kāśikā bhāva and karaṇa alternatives, before the independent girinadyādi supplement. | Second-member identity and semantic role, source and target positions, sounds and proposed span. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
theorem exactAction : RuleExact "8.4.10" action ActionSpec := by
  refine ⟨?_,⟨{milk with pana := .instrument,place := .other},by decide⟩,⟨milk,by decide⟩⟩
  intro q
  simp [action,ActionSpec,run_optional,members_iff,and_assoc]

def slots (q : Compound) :=
  q.inFirst && !q.yuvadi && [Position.stemEnd,.num,.inflection].contains q.target

def Slots (q : Compound) :=
  q.inFirst = true ∧ q.yuvadi = false ∧
    (q.target = .stemEnd ∨ q.target = .num ∨ q.target = .inflection)

theorem slots_iff (q : Compound) : slots q = true ↔ Slots q := by
  simp [slots,Slots,and_assoc]

def stemOption (q : Compound) := run q.w (slots q) .optional
def StemSpec (q : Compound) := Path q.w ∧ Slots q ∧ EitherForm q.w

def mono (q : Compound) :=
  run q.w (slots q && syllables q.secondForm == 1)

def MonoSpec (q : Compound) :=
  Path q.w ∧ Slots q ∧ (∃ x, nuclei q.secondForm = [x]) ∧ Changes q.w

def velar (q : Compound) :=
  run q.w (slots q && q.secondForm.any (fun x => (base x).any ku.contains))

def VelarSpec (q : Compound) :=
  Path q.w ∧ Slots q ∧
  (∃ x ∈ q.secondForm, ∃ sym ∈ [Sound.k,.kh,.g,.gh,.«ṅ»], base x = some sym) ∧
  Changes q.w

private def yuga : Compound :=
  {w := propose (lit .r) [lit .a,lit .y,lit .u,lit .g,lit .e],
    first := "vastra",second := "yuga",target := .inflection,
    secondForm := [lit .y,lit .u,lit .g,lit .a]}

private def young : Compound :=
  {w := propose (lit .r) [lit .y,lit .a,lit .y,.plain .uu],
    first := "ārya",second := "yuvan",target := .stemEnd,yuvadi := true}

-- coverage: 8.4.11 | exactStem | Permit both dentals and retroflexes at a second-member stem end, num or inflection, subject to yuvādi exclusion.
-- reading: 8.4.11 | exactStem | Kāśikā second-member stem analysis with the yuvādi supplement before obligatory 12 and 13. | History of the target n within the compound, lexical yuvādi membership and phonological route. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
theorem exactStem : RuleExact "8.4.11" stemOption StemSpec := by
  refine ⟨?_,⟨yuga,by decide⟩,⟨young,by decide⟩⟩
  intro q
  simp [stemOption,StemSpec,run_optional,slots_iff]

-- coverage: 8.4.12 | exactMono | Make ṇ obligatory in all three positions when the second nominal member has one vowel.
-- reading: 8.4.12 | exactMono | Kāśikā taking the repeated ṇ as ending optionality while keeping the three loci. | The 11 analysis with the complete pre-inflectional second member and proposed edit. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
theorem exactMono : RuleExact "8.4.12" mono MonoSpec := by
  let ex : Compound := {milk with
    second := "pa",secondForm := [lit .p,lit .a],target := .inflection,
    w := propose (lit .r) [lit .a,lit .p,lit .e]}
  refine ⟨?_,⟨ex,by decide⟩,⟨yuga,by decide⟩⟩
  intro q
  simp [mono,MonoSpec,run_required,slots_iff,count_eq,List.length_eq_one_iff,and_assoc]

private theorem ku_iff (x : Letter) :
    (base x).any ku.contains = true ↔
      ∃ sym ∈ [Sound.k,.kh,.g,.gh,.«ṅ»], base x = some sym := by
  cases base x <;> simp [ku]

-- coverage: 8.4.13 | exactVelar | Make ṇ obligatory in all three positions when the second member contains any velar.
-- reading: 8.4.13 | exactVelar | Kāśikā ka-varga including the nasal. A single vowel is no longer required. | The 11 analysis with the complete second member, actual interveners and proposed change. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
theorem exactVelar : RuleExact "8.4.13" velar VelarSpec := by
  refine ⟨?_,⟨yuga,by decide⟩,⟨{yuga with target := .second},by decide⟩⟩
  intro q
  simp [velar,VelarSpec,run_required,slots_iff,List.any_eq_true,ku_iff,and_assoc]


/-!
## From a preverb into a root, formative, ending or second preverb

An upasarga has a particular verbal dependency. A preceding pra in a
compound with a different governor is insufficient. The verb key in
this section is the lexical entry, never merely the current surface
form. For the citation test we use the original root sounds before
phonological alternations, stripping it markers but retaining the
original ṇ. In 17 the keys in finite form identify their conventional
roots even before other endings. The ni record gives the root governed
by that preverb. Its dependency and its adjacency to the root are
different facts. The source-to-n span ends at n of ni. The separate
niGap lists every constituent between the end of ni and the beginning
of the verbal unit, in order. Material internal to the root, including
a reduplicative syllable, belongs to the verbal unit. The tense augment
aṭ is external to that unit as explained by the Nyāsa.

The locative requires immediate succession (1.1.66). The Nyāsa on 17
invokes this explicitly and explains the special admission of aṭ before
gad and the other listed roots, e.g. pra-ni-a-gadat. We use its reading
of ca as adding this case in 17. For the separate residual locative
śeṣe in 18 we require adjacency, with no further aṭ extension assumed.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.17.htm

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.14.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.15.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.18.htm
-/
inductive Source where
  | upasarga (governs : Nat)
  | antar
  | other
  deriving DecidableEq

inductive Locus where
  | root
  | formative (affix : String)
  | ending (lakara form : String)
  | ni (governs : Nat)
  | krt
  | ayana
  | other
  deriving DecidableEq

inductive BetweenNiAndRoot where
  | augmentAt
  | preverb (name : String)
  | word (name : String)
  | other (sounds : List Letter)
  deriving DecidableEq

structure Verbal where
  w : Span
  source : Source
  node : Nat
  verb : String
  citation : List Letter := []
  locus : Locus := .root
  ghu : Bool := false
  niGap : List BetweenNiAndRoot := []
  following : Option Letter := none
  finalN : Bool := false
  region : Bool := false
  krtBase : List Letter := []
  extensionAtKrt : Option String := none

def attached (q : Verbal) :=
  match q.source with
  | .upasarga index => index == q.node
  | _ => false

def Prefix (q : Verbal) := Path q.w ∧ q.source = .upasarga q.node

private theorem attached_iff (q : Verbal) :
    attached q = true ↔ q.source = .upasarga q.node := by
  cases h : q.source <;> simp [attached,h]

def applyVerb (q : Verbal) (guard : Bool) (m := Mode.required) :=
  run q.w (attached q && guard) m

theorem verb_required (q : Verbal) (b : Bool) :
    applyVerb q b = true ↔ Prefix q ∧ b = true ∧ Changes q.w := by
  simp [applyVerb,run_required,attached_iff,Prefix,and_assoc]

theorem verb_optional (q : Verbal) (b : Bool) :
    applyVerb q b .optional = true ↔ Prefix q ∧ b = true ∧ EitherForm q.w := by
  simp [applyVerb,run_optional,attached_iff,Prefix,and_assoc]

def initialN (q : Verbal) :=
  q.locus == .root && q.citation.head? == some (lit .«ṇ»)

def InitialN (q : Verbal) :=
  q.locus = .root ∧ ∃ tail, q.citation = lit .«ṇ» :: tail

private theorem initial_iff (q : Verbal) : initialN q = true ↔ InitialN q := by
  cases h : q.citation <;> simp [initialN,InitialN,h]

def restored (q : Verbal) := applyVerb q (initialN q)
def RestoredSpec (q : Verbal) := Prefix q ∧ InitialN q ∧ Changes q.w

private def nam : Verbal :=
  {w := propose (lit .r) [lit .a],source := .upasarga 5,node := 5,
    verb := "nam",citation := [lit .«ṇ»,lit .a,lit .m]}

-- coverage: 8.4.14 | exactRestore | Restore the n of an originally ṇ-initial root after its preverb, inside or outside a compound.
-- reading: 8.4.14 | exactRestore | Kāśikā terminating the compound condition and checking the particular preverb dependency, before exceptions. | Root citation and current target locus, preverb and governed root indices, sounds and proposed output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
theorem exactRestore : RuleExact "8.4.14" restored RestoredSpec := by
  refine ⟨?_,⟨nam,by decide⟩,⟨{nam with source := .upasarga 4},by decide⟩⟩
  intro q
  simp [restored,RestoredSpec,verb_required,initial_iff]

def presentStem (q : Verbal) :=
  applyVerb q ([("hi",Locus.formative "śnu"),("mīñ",.formative "śnā")].contains (q.verb,q.locus))

def PresentSpec (q : Verbal) :=
  Prefix q ∧ ((q.verb = "hi" ∧ q.locus = .formative "śnu") ∨
    (q.verb = "mīñ" ∧ q.locus = .formative "śnā")) ∧ Changes q.w

private def hinu : Verbal :=
  {w := propose (lit .r) [lit .a,lit .h,lit .i],source := .upasarga 1,node := 1,
    verb := "hi",locus := .formative "śnu"}

-- coverage: 8.4.15 | exactPresent | Retroflex the formative n in hinu and mīnā, retaining eligibility under vowel changes.
-- reading: 8.4.15 | exactPresent | Kāśikā and Nyāsa on hi with śnu and mīñ with śnā, excluding an unrelated n after those roots. | Original pairing of root and formative, verbal dependency and the current sound path. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
theorem exactPresent : RuleExact "8.4.15" presentStem PresentSpec := by
  refine ⟨?_,⟨hinu,by decide⟩,⟨{hinu with locus := .other},by decide⟩⟩
  intro q
  simp [presentStem,PresentSpec,verb_required]

def imperative (q : Verbal) := applyVerb q (q.locus == .ending "loṭ" "āni")
def ImperativeSpec (q : Verbal) :=
  Prefix q ∧ (∃ l f, q.locus = .ending l f ∧ l = "loṭ" ∧ f = "āni") ∧ Changes q.w

private def prayani : Verbal :=
  {w := propose (lit .r) [lit .a,lit .y,.plain .aa],source := .upasarga 3,node := 3,
    verb := "yāti",locus := .ending "loṭ" "āni"}

-- coverage: 8.4.16 | exactImperative | Change the n of āni specifically as an imperative substitute following a governing preverb.
-- reading: 8.4.16 | exactImperative | Kāśikā requiring loṭ and excluding homophonous nominal sequences. | Origin and form of the ending, verbal dependency, intervening segments and proposed span. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
theorem exactImperative : RuleExact "8.4.16" imperative ImperativeSpec := by
  refine ⟨?_,⟨prayani,by decide⟩,⟨{prayani with locus := .other},by decide⟩⟩
  intro q
  simp [imperative,ImperativeSpec,verb_required]

def listed (q : Verbal) :=
  q.ghu || ["gad","nad","pat","pad","māṅ","meṅ","syati","hanti","yāti","vāti",
    "drāti","psāti","vapati","vahati","śāmyati","cinoti","degdhi"].contains q.verb

def Listed (q : Verbal) :=
  q.ghu = true ∨ q.verb = "gad" ∨ q.verb = "nad" ∨ q.verb = "pat" ∨ q.verb = "pad" ∨
  q.verb = "māṅ" ∨ q.verb = "meṅ" ∨ q.verb = "syati" ∨ q.verb = "hanti" ∨
  q.verb = "yāti" ∨ q.verb = "vāti" ∨ q.verb = "drāti" ∨ q.verb = "psāti" ∨
  q.verb = "vapati" ∨ q.verb = "vahati" ∨ q.verb = "śāmyati" ∨
  q.verb = "cinoti" ∨ q.verb = "degdhi"

theorem listed_iff (q : Verbal) : listed q = true ↔ Listed q := by
  simp [listed,Listed]

def beforeGad : List BetweenNiAndRoot → Bool
  | [] | [.augmentAt] => true
  | _ => false

theorem beforeGad_iff (xs : List BetweenNiAndRoot) :
    beforeGad xs = true ↔ xs = [] ∨ xs = [.augmentAt] := by
  cases xs with
  | nil => simp [beforeGad]
  | cons x tail => cases x <;> cases tail <;> simp [beforeGad]

def niFixed (q : Verbal) :=
  applyVerb q (q.locus == .ni q.node && beforeGad q.niGap && listed q)

def NiFixedSpec (q : Verbal) :=
  Prefix q ∧ q.locus = .ni q.node ∧ (q.niGap = [] ∨ q.niGap = [.augmentAt]) ∧
    Listed q ∧ Changes q.w

private def nimes : Verbal :=
  {w := propose (lit .r) [lit .a],source := .upasarga 1,node := 1,verb := "meṅ",
    citation := [lit .m,lit .e],locus := .ni 1}

-- coverage: 8.4.17 | exactNi | Require ṇ in ni after an earlier governing prefix with the specified roots including ghu and both mā entries.
-- reading: 8.4.17 | exactNi | Kāśikā mā as māṅ and meṅ. Nyāsa on 1.1.66 permits direct succession or aṭ alone. | Both prefix dependencies, full gap from ni to root, lexical root, ghu status and proposed span. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.17.htm
theorem exactNi : RuleExact "8.4.17" niFixed NiFixedSpec := by
  refine ⟨?_,⟨nimes,by decide⟩,⟨{nimes with locus := .ni 4},by decide⟩⟩
  intro q
  simp [niFixed,NiFixedSpec,verb_required,beforeGad_iff,listed_iff,and_assoc]

def remainder (q : Verbal) :=
  applyVerb q (q.locus == .ni q.node && q.niGap.isEmpty && !listed q && !q.citation.isEmpty &&
    ![some (lit .k),some (lit .kh)].contains q.citation.head? &&
    q.citation.getLast? != some (lit .«ṣ»)) .optional

def RemainderSpec (q : Verbal) :=
  Prefix q ∧ q.locus = .ni q.node ∧ q.niGap = [] ∧ ¬Listed q ∧ q.citation ≠ [] ∧
  (∀ tail, q.citation ≠ lit .k :: tail) ∧ (∀ tail, q.citation ≠ lit .kh :: tail) ∧
  (∀ pre, q.citation ≠ pre ++ [lit .«ṣ»]) ∧ EitherForm q.w

private def nipac : Verbal :=
  {nimes with verb := "pac",citation := [lit .p,lit .a,lit .c]}

-- coverage: 8.4.18 | exactRemainder | Allow either n or ṇ of ni directly before remaining roots except original k or kh initials and ṣ finals.
-- reading: 8.4.18 | exactRemainder | Kāśikā residual locative with 1.1.66 adjacency, taking the aṭ supplement as specific to 17. Both edges in upadeśa. | Original root phones and entry, ghu, full gap from ni to root, both preverb dependencies and sound path. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
theorem exactRemainder : RuleExact "8.4.18" remainder RemainderSpec := by
  refine ⟨?_,⟨nipac,by decide⟩,⟨nimes,by decide⟩⟩
  intro q
  simp [remainder,RemainderSpec,verb_optional,← Bool.not_eq_true,listed_iff,
    List.head?_eq_some_iff,List.getLast?_eq_some_iff,not_or,and_assoc]

private def gadAt : Verbal :=
  {nimes with verb := "gad",citation := [lit .g,lit .a,lit .d],niGap := [.augmentAt]}

/-- Only the constituents following ni differ in these controls. The
source-to-n replacement, the two dependencies and the root are fixed. -/
theorem gad_controls :
    niFixed {gadAt with niGap := []} = true ∧
    niFixed gadAt = true ∧
    niFixed {gadAt with niGap := [.word "gām"]} = false ∧
    niFixed {gadAt with niGap := [.preverb "upa"]} = false ∧
    niFixed {gadAt with niGap := [.preverb "upa",.augmentAt]} = false := by decide

theorem pac_controls :
    remainder nipac = true ∧
    remainder {nipac with w := propose (lit .r) [lit .a] .n} = true ∧
    remainder {nipac with niGap := [.word "gām"]} = false ∧
    remainder {nipac with niGap := [.preverb "upa"]} = false ∧
    remainder {nipac with niGap := [.augmentAt]} = false := by decide

theorem ni_disjoint (q : Verbal) (h : niFixed q = true) : remainder q = false := by
  have ht := (verb_required _ _).mp h
  have hl := ((Bool.and_eq_true _ _).mp ht.2.1).2
  simp [remainder,hl,applyVerb,run]


/-!
## An 'breathe', han and antar

The numbering here distinguishes aniteḥ and antaḥ as in the pinned
text and the Kāśikā. We take 20 as the special grant for a final n
overriding 37. We do not divide antaḥ again to impose one-sound
proximity on 19. In 21 the first n belongs to a copy of the same root.
The Nyāsa explains that n normally blocks transmission to the second
site, which explains why the two changes are made together.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.19.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.21.htm
-/

def breathe (q : Verbal) := q.locus == .root && q.verb == "aniti"
def Breathe (q : Verbal) := q.locus = .root ∧ q.verb = "aniti"

def breath (q : Verbal) := applyVerb q (breathe q)
def BreathSpec (q : Verbal) := Prefix q ∧ Breathe q ∧ Changes q.w

def vocative (q : Verbal) := applyVerb q (q.finalN && breathe q)
def EdgeSpec (q : Verbal) := Prefix q ∧ Breathe q ∧ q.finalN = true ∧ Changes q.w

private def praniti : Verbal :=
  {w := propose (lit .r) [.plain .aa],source := .upasarga 2,node := 2,verb := "aniti"}

-- coverage: 8.4.19 | exactBreath | Retroflex the root n of an ‘breathe’ after its preverb without a one-sound proximity restriction.
-- reading: 8.4.19 | exactBreath | Kāśikā with 19 and 20 separate, applying the general transparent path before the special edge clause. | Root entry and locus, governing prefix, intervening positions and proposed result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
theorem exactBreath : RuleExact "8.4.19" breath BreathSpec := by
  refine ⟨?_,⟨praniti,by decide⟩,⟨nam,by decide⟩⟩
  intro q
  simp [breath,BreathSpec,verb_required,breathe,Breathe]

-- coverage: 8.4.20 | exactEdge | Require ṇ even when this n of an is pada-final, overriding the general final prohibition.
-- reading: 8.4.20 | exactEdge | Kāśikā main antaḥ reading as a special word-edge grant, independent of the cause of finality. | Status of the root n at the pada edge and the same lexical and sound analysis as 19. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
theorem exactEdge : RuleExact "8.4.20" vocative EdgeSpec := by
  refine ⟨?_,⟨{praniti with finalN := true},by decide⟩,⟨praniti,by decide⟩⟩
  intro q
  simp [vocative,EdgeSpec,verb_required,breathe,Breathe,and_assoc,and_left_comm,and_comm]

/-- The first path ends at the n of the reduplicative syllable.
The same verbal analysis supplies the following root n. Its output
field now covers both sites including the intervening tail of the copy. -/
structure Echo where
  q : Verbal
  copyOf : Option Nat
  between : List Letter
  second : Letter

def double (e : Echo) :=
  soundPath e.q.w && attached e.q && breathe e.q &&
  e.copyOf == some e.q.node && e.second == lit .n &&
  e.q.w.out == (e.q.w.emit .«ṇ» ++ e.between ++ [lit .«ṇ»])

def DoubleSpec (e : Echo) :=
  Prefix e.q ∧ Breathe e.q ∧ e.copyOf = some e.q.node ∧ e.second = lit .n ∧
  e.q.w.out = [e.q.w.src] ++ e.q.w.gap.flatMap Unit.spell ++
    (lit .«ṇ» :: (e.between ++ [lit .«ṇ»]))

private def praninis : Echo :=
  ⟨{praniti with
    w := {praniti.w with out := [lit .r,.plain .aa,lit .«ṇ»,lit .i,lit .«ṇ»]}},
    some 2,[lit .i],lit .n⟩

-- coverage: 8.4.21 | exactBoth | Change both the copied and the root n of reduplicated an in a single span after a preverb.
-- reading: 8.4.21 | exactBoth | Kāśikā and Nyāsa requiring the joint substitution across the normally opaque copy-initial n. | Both n sounds, origin of the copy, intervening copy material, root and prefix indices, whole proposed output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
theorem exactBoth : RuleExact "8.4.21" double DoubleSpec := by
  refine ⟨?_,⟨praninis,by decide⟩,⟨{praninis with copyOf := none},by decide⟩⟩
  intro e
  simp [double,DoubleSpec,sound_iff,attached_iff,breathe,Prefix,Breathe,
    Span.emit,List.append_assoc,and_assoc]

def prior (w : Span) := (w.src :: w.gap.flatMap Unit.spell).getLast?

def kill (q : Verbal) :=
  q.locus == .root && q.verb == "hanti" && prior q.w == some (lit .a)

def Han (q : Verbal) :=
  q.locus = .root ∧ q.verb = "hanti" ∧
    ∃ pre, q.w.src :: q.w.gap.flatMap Unit.spell = pre ++ [lit .a]

theorem kill_iff (q : Verbal) : kill q = true ↔ Han q := by
  simp [kill,Han,prior,List.getLast?_eq_some_iff,and_assoc]

def hanRun (q : Verbal) := applyVerb q (kill q)
def HanSpec (q : Verbal) := Prefix q ∧ Han q ∧ Changes q.w

private def prahan : Verbal :=
  {w := propose (lit .r) [lit .a,lit .h,lit .a],source := .upasarga 0,node := 0,verb := "hanti"}

-- coverage: 8.4.22 | exactHan | Change n of han after its preverb only with short a immediately before n.
-- reading: 8.4.22 | exactHan | Kāśikā at as a short quantity, excluding the ghna and ghāna sequences, before 23. | Actual pre-n span after sound changes, root identity, prefix dependency and outcome. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
theorem exactHan : RuleExact "8.4.22" hanRun HanSpec := by
  refine ⟨?_,⟨prahan,by decide⟩,
    ⟨{prahan with w := propose (lit .r) [.plain .aa,lit .gh,.plain .aa]},by decide⟩⟩
  intro q
  simp [hanRun,HanSpec,verb_required,kill_iff]

def hanChoice (q : Verbal) :=
  applyVerb q (kill q && q.following.any [lit .v,lit .m].contains) .optional

def HanChoiceSpec (q : Verbal) :=
  Prefix q ∧ Han q ∧ (q.following = some (lit .v) ∨ q.following = some (lit .m)) ∧ EitherForm q.w

-- coverage: 8.4.23 | exactHanChoice | Make the preceding han result optional exactly before v or m.
-- reading: 8.4.23 | exactHanChoice | Kāśikā v or m on the right with the short a condition of 22 retained as in the pinned analysis. | Han contact, preverb dependency, immediate following segment if present and candidate output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
theorem exactHanChoice : RuleExact "8.4.23" hanChoice HanChoiceSpec := by
  refine ⟨?_,⟨{prahan with following := some (lit .m)},by decide⟩,⟨prahan,by decide⟩⟩
  intro q
  cases h : q.following <;>
    simp [hanChoice,HanChoiceSpec,verb_optional,kill_iff,h,and_assoc]

/-- For 24 and 25 the source classification denotes the preceding
word antar itself. Its triggering r is the final sound of that word.
The word need not be an upasarga. -/
def inside (q : Verbal) :=
  q.source == .antar && q.w.src == lit .r && !q.region

def Inside (q : Verbal) :=
  q.source = .antar ∧ q.w.src = lit .r ∧ q.region = false

def internalHan (q : Verbal) := run q.w (inside q && kill q)
def InsideHanSpec (q : Verbal) := Path q.w ∧ Inside q ∧ Han q ∧ Changes q.w

private def antarHan := {prahan with source := .antar,w := propose (lit .r) [lit .h,lit .a]}

-- coverage: 8.4.24 | exactInsideHan | Require ṇ in han after antar only with preceding short a and without regional denotation.
-- reading: 8.4.24 | exactInsideHan | Kāśikā returning to the short a test, excluding place use and independent of upasarga status. | Source word, han entry and root n, regional meaning, complete sound path and proposed span. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
theorem exactInsideHan : RuleExact "8.4.24" internalHan InsideHanSpec := by
  refine ⟨?_,⟨antarHan,by decide⟩,⟨{antarHan with region := true},by decide⟩⟩
  intro q
  simp [internalHan,InsideHanSpec,run_required,inside,Inside,kill_iff,and_assoc]

def ayana (q : Verbal) := run q.w (inside q && q.locus == .ayana)
def AyanaSpec (q : Verbal) := Path q.w ∧ Inside q ∧ q.locus = .ayana ∧ Changes q.w

private def antarAyana : Verbal :=
  {source := .antar,node := 0,verb := "",locus := .ayana,
    w := propose (lit .r) [lit .a,lit .y,lit .a]}

-- coverage: 8.4.25 | exactAyana | Require ṇ of ayana after antar while excluding regional designation.
-- reading: 8.4.25 | exactAyana | Kāśikā carrying the antar and adeśa conditions to ayana. | The specific n belonging to ayana, preceding word, place sense and sound path. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
theorem exactAyana : RuleExact "8.4.25" ayana AyanaSpec := by
  refine ⟨?_,⟨antarAyana,by decide⟩,⟨{antarAyana with region := true},by decide⟩⟩
  intro q
  simp [ayana,AyanaSpec,inside,Inside,run_required,and_assoc]


/-!
## Two Vedic extensions

An avagraha here is the indicated division in the separate word
recitation. The operation itself is tested on connected speech, with
the division located by the position just after the preceding member's
terminal ṛ. At 27 the target is the pronoun replacement nas of 8.1.21.
The preverb extension involving bahulam at 28 is a separate prescription.
-/
structure Recitation where
  q : Compound
  vedic : Bool
  sourceIndex : Nat
  divisions : List Nat

def divided (r : Recitation) :=
  run r.q.w (r.vedic && members r.q && r.q.w.src == lit .«ṛ» &&
    r.divisions.contains (r.sourceIndex + 1))

def DividedSpec (r : Recitation) :=
  Path r.q.w ∧ r.vedic = true ∧ Members r.q ∧ r.q.w.src = lit .«ṛ» ∧
    (∃ cut ∈ r.divisions, cut = r.sourceIndex.succ) ∧ Changes r.q.w

private def nrmana : Compound :=
  {w := propose (lit .«ṛ») [lit .m,lit .a],first := "nṛ",second := "manas"}

-- coverage: 8.4.26 | exactDivision | Trigger ṇ in Vedic compounds from the preceding member’s ṛ marked off by an avagraha in the separate recitation.
-- reading: 8.4.26 | exactDivision | Kāśikā and Nyāsa on the actual ṛ at a Vedic word division, with saṃhitā retained for the edit. | Compound endpoints, source position and avagraha cut positions, register and proposed span. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
theorem exactDivision : RuleExact "8.4.26" divided DividedSpec := by
  refine ⟨?_,⟨⟨nrmana,true,1,[2]⟩,by decide⟩,⟨⟨nrmana,true,1,[3]⟩,by decide⟩⟩
  intro r
  simp [divided,DividedSpec,run_required,members_iff,and_assoc]

structure Pronoun where
  w : Span
  vedic : Bool
  inRoot : Bool
  sourceEntry : String
  underlying : String
  substitute : String

def vedicNas (p : Pronoun) :=
  run p.w (p.vedic && p.underlying == "asmad" && p.substitute == "nas" &&
    (p.inRoot || ["uru","ṣu"].contains p.sourceEntry))

def NasSpec (p : Pronoun) :=
  Path p.w ∧ p.vedic = true ∧ p.underlying = "asmad" ∧ p.substitute = "nas" ∧
  (p.inRoot = true ∨ p.sourceEntry = "uru" ∨ p.sourceEntry = "ṣu") ∧ Changes p.w

private def uru : Pronoun := ⟨propose (lit .r) [lit .u],true,false,"uru","asmad","nas"⟩

-- coverage: 8.4.27 | exactNas | Retroflex Vedic nas replacing asmad after a trigger inside a verbal root or in uru or ṣu.
-- reading: 8.4.27 | exactNas | Kāśikā with 8.1.21 pronoun origin, before the distinct bahulam treatment after a prefix. | Pronoun and replacement identity, origin of the trigger, Vedic register and contact sounds. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
theorem exactNas : RuleExact "8.4.27" vedicNas NasSpec := by
  refine ⟨?_,⟨uru,by decide⟩,⟨{uru with underlying := "other"},by decide⟩⟩
  intro p
  simp [vedicNas,NasSpec,run_required,and_assoc]

/-!
## When final ṣ cannot be the cause

The [Nyāsa](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.35.htm)
contrasts a following pada with mere kap in susarpiṣkeṇa. The trigger
must be at the right edge and the next constituent must be a pada.
The veto concerns this source, not every possible cause in the utterance.
-/
structure Edge where
  w : Span
  offset : Nat
  wordLength : Nat
  followingPada : Bool

def boundary (q : Edge) :=
  run q.w (q.w.src == lit .«ṣ» && q.offset + 1 == q.wordLength && q.followingPada) .forbidden

def BoundarySpec (q : Edge) :=
  Path q.w ∧ q.w.src = lit .«ṣ» ∧ q.offset.succ = q.wordLength ∧
    q.followingPada = true ∧ Keeps q.w

private def nispana : Edge := ⟨propose (lit .«ṣ») [lit .p,.plain .aa] .n,2,3,true⟩

-- coverage: 8.4.35 | exactBoundary | Bar retroflexion from a final ṣ when the next constituent is a pada, retaining n across the entire candidate span.
-- reading: 8.4.35 | exactBoundary | Kāśikā and Nyāsa locative reading of padāntāt, excluding a merely following suffix such as kap. | Offset of ṣ in its word, word length, pada status of the following constituent and actual sounds. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.35.htm
theorem exactBoundary : RuleExact "8.4.35" boundary BoundarySpec := by
  refine ⟨?_,⟨nispana,by decide⟩,⟨{nispana with followingPada := false},by decide⟩⟩
  intro q
  simp [boundary,BoundarySpec,run_forbidden,and_assoc]


/-!
## Primary suffixes

For 29 the n must actually belong to the kṛt, including a substituted
n of niṣṭhā. The independent supplement for nirviṇṇa is separate.
The preceding sound is taken from the span, not the lexical spelling.
At 30–32 the base is the one on which the kṛt **was prescribed**.
Thus intervening yaK or later loss of ṇi does not change its history.
The field extensionAtKrt gives the last derivational extension of the
root, with the technical ṇi family normalized to "ṇi", or none for
the simple root. krtBase supplies its sound shape before the subsequent
grade operations. At 32 the nasal is read as anusvāra prior to the
later homorganic substitution, as explained by the Nyāsa.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.31.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.32.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.34.htm
-/

def krtAfterVowel (q : Verbal) := q.locus == .krt && (prior q.w).any vowel
def Krt (q : Verbal) :=
  q.locus = .krt ∧ ∃ x, prior q.w = some x ∧ Vowel x

theorem krt_iff (q : Verbal) : krtAfterVowel q = true ↔ Krt q := by
  cases h : prior q.w <;> simp [krtAfterVowel,Krt,h,vowel_iff]

def primary (q : Verbal) := applyVerb q (krtAfterVowel q)
def PrimarySpec (q : Verbal) := Prefix q ∧ Krt q ∧ Changes q.w

private def journey : Verbal :=
  {w := propose (lit .r) [lit .a,lit .y,.plain .aa],
    node := 3,source := .upasarga 3,verb := "yāti",locus := .krt,
    krtBase := [lit .y,.plain .aa]}

-- coverage: 8.4.29 | exactPrimary | Change a postvocalic kṛt n following a trigger in the governing preverb, including n substituted in niṣṭhā.
-- reading: 8.4.29 | exactPrimary | Kāśikā testing the immediately preceding vowel before subsequent exceptions and the separate nirviṇṇa supplement. | Kṛt provenance of n, verb-prefix dependency, transmitted sounds and proposed result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
theorem exactPrimary : RuleExact "8.4.29" primary PrimarySpec := by
  refine ⟨?_,⟨journey,by decide⟩,
    ⟨{journey with
      verb := "bhuj",w := propose (lit .r) [lit .i,lit .bh,lit .u,lit .g]},by decide⟩⟩
  intro q
  simp [primary,PrimarySpec,verb_required,krt_iff]

def causative (q : Verbal) :=
  applyVerb q (krtAfterVowel q && q.extensionAtKrt == some "ṇi") .optional

def CausativeSpec (q : Verbal) :=
  Prefix q ∧ Krt q ∧ q.extensionAtKrt = some "ṇi" ∧ EitherForm q.w

private def send : Verbal := {journey with
  extensionAtKrt := some "ṇi",krtBase := [lit .y,.plain .aa,lit .p,lit .i],
  w := propose (lit .r) [lit .a,lit .y,.plain .aa,lit .p,lit .a] .n}

-- coverage: 8.4.30 | exactNiKrt | Offer either n or ṇ in a postvocalic kṛt prescribed after ṇi, despite intervening material such as yaK.
-- reading: 8.4.30 | exactNiKrt | Kāśikā vihita reading retaining the original ṇi analysis and the vowel requirement from 29. | Extension at the time of kṛt assignment, prefix dependency, provenance of n and the actual span. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
theorem exactNiKrt : RuleExact "8.4.30" causative CausativeSpec := by
  refine ⟨?_,⟨send,by decide⟩,⟨journey,by decide⟩⟩
  intro q
  simp [causative,CausativeSpec,verb_optional,krt_iff,and_assoc]

def ic (x : Letter) := (base x).any (decode .i 4).contains
def hal (x : Letter) := (base x).any (decode .h 14).contains

def Ic (x : Letter) :=
  ∃ sym ∈ [Sound.i,.u,.«ṛ»,.«ḷ»,.e,.o,.ai,.au], base x = some sym
def Hal (x : Letter) := (∃ sym, base x = some sym) ∧ ¬Vowel x

theorem ic_iff (x : Letter) : ic x = true ↔ Ic x := by
  have h : decode .i 4 = [.i,.u,.«ṛ»,.«ḷ»,.e,.o,.ai,.au] := by decide
  unfold ic Ic
  cases base x <;> simp [h]

theorem hal_iff (x : Letter) : hal x = true ↔ Hal x := by
  unfold hal Hal
  rw [← vowel_iff]
  unfold vowel
  cases base x with
  | none => simp
  | some sym =>
    simp
    cases sym <;> decide

def initialHal (xs : List Letter) := xs.head?.any hal
def initialIc (xs : List Letter) := xs.head?.any ic
def finalHal (xs : List Letter) := xs.getLast?.any hal

def InitialHal (xs : List Letter) := ∃ x, xs.head? = some x ∧ Hal x
def InitialIc (xs : List Letter) := ∃ x, xs.head? = some x ∧ Ic x
def FinalHal (xs : List Letter) := ∃ x, xs.getLast? = some x ∧ Hal x

theorem initial_hal (xs : List Letter) : initialHal xs = true ↔ InitialHal xs := by
  cases xs <;> simp [initialHal,InitialHal,hal_iff]

theorem initial_ic (xs : List Letter) : initialIc xs = true ↔ InitialIc xs := by
  cases xs <;> simp [initialIc,InitialIc,ic_iff]

theorem final_hal (xs : List Letter) : finalHal xs = true ↔ FinalHal xs := by
  cases h : xs.getLast? <;> simp [finalHal,FinalHal,h,hal_iff]

def penultimateIc (xs : List Letter) := xs.dropLast.getLast?.any ic
def PenultimateIc (xs : List Letter) := ∃ pre x y, xs = pre ++ [x,y] ∧ Ic x

theorem penult_iff (xs : List Letter) : penultimateIc xs = true ↔ PenultimateIc xs := by
  have h : penultimateIc xs = true ↔ ∃ x, xs.dropLast.getLast? = some x ∧ Ic x := by
    cases he : xs.dropLast.getLast? <;> simp [penultimateIc,he,ic_iff]
  rw [h]
  constructor
  · rintro ⟨x,hx,hi⟩
    obtain ⟨pre,hpre⟩ := List.getLast?_eq_some_iff.mp hx
    cases hy : xs.getLast? with
    | none =>
      have hz : xs = [] := by simpa using hy
      simp [hz] at hpre
    | some y =>
      refine ⟨pre,x,y,?_,hi⟩
      obtain ⟨initial,hinit⟩ := List.getLast?_eq_some_iff.mp hy
      rw [hinit,List.dropLast_append_of_ne_nil (by simp)] at hpre
      have he : initial = pre ++ [x] := by simpa using hpre
      rw [hinit,he,List.append_assoc]
      rfl
  · rintro ⟨pre,x,y,rfl,hi⟩
    refine ⟨x,?_,hi⟩
    rw [List.dropLast_append_of_ne_nil (by simp)]
    simp

def consonantStart (q : Verbal) :=
  applyVerb q (krtAfterVowel q && initialHal q.krtBase && penultimateIc q.krtBase) .optional

def ConsonantStartSpec (q : Verbal) :=
  Prefix q ∧ Krt q ∧ InitialHal q.krtBase ∧ PenultimateIc q.krtBase ∧ EitherForm q.w

private def anger : Verbal := {journey with
  verb := "kup",krtBase := [lit .k,lit .u,lit .p],
  w := propose (lit .r) [lit .a,lit .k,lit .o,lit .p,lit .a] .n}

-- coverage: 8.4.31 | exactPenultimate | Allow n and ṇ in postvocalic kṛt after a consonant-initial root with penultimate ic.
-- reading: 8.4.31 | exactPenultimate | Kāśikā hal qualifying the beginning, ic the penultimate sound of the root, and ca carrying optionality. | Entire root at assignment of kṛt, actual postvocalic target, prefix relation and contact. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
theorem exactPenultimate : RuleExact "8.4.31" consonantStart ConsonantStartSpec := by
  refine ⟨?_,⟨anger,by decide⟩,⟨journey,by decide⟩⟩
  intro q
  simp [consonantStart,ConsonantStartSpec,verb_optional,krt_iff,
    initial_hal,penult_iff,and_assoc]

def numLimit (q : Verbal) :=
  applyVerb q (krtAfterVowel q && finalHal q.krtBase && q.krtBase.contains .anusvara)
    (if initialIc q.krtBase then .required else .forbidden)

def NumLimitSpec (q : Verbal) :=
  Prefix q ∧ Krt q ∧ FinalHal q.krtBase ∧ Letter.anusvara ∈ q.krtBase ∧
  ((InitialIc q.krtBase ∧ Changes q.w) ∨ (¬InitialIc q.krtBase ∧ Keeps q.w))

private def swing : Verbal := {journey with
  verb := "iṅkh",krtBase := [lit .i,.anusvara,lit .kh],
  w := propose (lit .r) [lit .e,.anusvara,lit .kh,lit .a]}

private def mang : Verbal := {journey with
  verb := "maṅg",krtBase := [lit .m,lit .a,.anusvara,lit .g],
  w := propose (lit .r) [lit .a,lit .m,lit .a,.anusvara,lit .g,lit .a] .n}

-- coverage: 8.4.32 | exactNasalBase | Among consonant-final bases with anusvāra require postvocalic kṛt ṇ only for initial ic and block it otherwise.
-- reading: 8.4.32 | exactNasalBase | Kāśikā niyama with Nyāsa on num as anusvāra and final consonant at kṛt assignment, so lost ṇi does not qualify. | Base at suffix assignment with nasal segment before parasavarṇa, prefix link, kṛt locus and actual sounds. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.32.htm
theorem exactNasalBase : RuleExact "8.4.32" numLimit NumLimitSpec := by
  refine ⟨?_,⟨swing,by decide⟩,⟨send,by decide⟩⟩
  intro q
  by_cases h : InitialIc q.krtBase <;>
    simp [numLimit,NumLimitSpec,initial_ic,h,applyVerb,run_required,run_forbidden,
      Prefix,attached_iff,krt_iff,final_hal,and_assoc]

theorem nasal_exclusion : numLimit mang = true ∧ primary mang = false := by decide


/-!
## Two lexical exceptions with different targets

The first option changes the n of the root itself. For example,
pranikṣaṇa can retain the initial n of nikṣ even though an independent ṇ is
present later. The veto concerns the **suffix**. Lexical identifiers
distinguish pūñ from pūṅ and preserve the exact entries of the Kāśikā.
We include the recorded extension of 34 to these roots followed by ṇi.
-/

def threeRoots (q : Verbal) :=
  applyVerb q (initialN q && ["niṃs","nikṣ","nind"].contains q.verb) .optional

def ThreeSpec (q : Verbal) :=
  Prefix q ∧ InitialN q ∧
  (q.verb = "niṃs" ∨ q.verb = "nikṣ" ∨ q.verb = "nind") ∧ EitherForm q.w

private def censure : Verbal := {nam with
  verb := "nind",citation := [lit .«ṇ»,lit .i,lit .n,lit .d],
  w := propose (lit .r) [lit .a] .n}

-- coverage: 8.4.33 | exactThree | Permit n or ṇ of the originally ṇ-initial roots niṃs, nikṣ and nind after a governing preverb.
-- reading: 8.4.33 | exactThree | Kāśikā exception to the root grant of 14, distinct from an operation on a following kṛt. | Actual root history and normalized lexical entry, source dependency, target position and span. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
theorem exactThree : RuleExact "8.4.33" threeRoots ThreeSpec := by
  refine ⟨?_,⟨censure,by decide⟩,⟨nam,by decide⟩⟩
  intro q
  simp [threeRoots,ThreeSpec,verb_optional,initial_iff,and_assoc]

def sevenRoots (q : Verbal) :=
  applyVerb q (krtAfterVowel q &&
    [none,some "ṇi"].contains q.extensionAtKrt &&
    ["bhā","bhū","pūñ","kam","gam","pyāyī","vep"].contains q.verb) .forbidden

def SevenSpec (q : Verbal) :=
  Prefix q ∧ Krt q ∧ (q.extensionAtKrt = none ∨ q.extensionAtKrt = some "ṇi") ∧
    (q.verb = "bhā" ∨ q.verb = "bhū" ∨ q.verb = "pūñ" ∨ q.verb = "kam" ∨
     q.verb = "gam" ∨ q.verb = "pyāyī" ∨ q.verb = "vep") ∧ Keeps q.w

private def purify : Verbal := {journey with
  verb := "pūñ",krtBase := [lit .p,.plain .uu],
  w := propose (lit .r) [lit .a,lit .p,lit .a,lit .v,lit .a] .n}

-- coverage: 8.4.34 | exactSeven | Block postvocalic kṛt ṇ from a preverb with the seven listed roots and their ṇi formations, including pūñ but excluding pūṅ.
-- reading: 8.4.34 | exactSeven | Kāśikā and Nyāsa on the homonyms and the supplementary ṇyanta prohibition. | Original lexical root, final extension at suffix assignment, provenance of n, prefix and actual path. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
theorem exactSeven : RuleExact "8.4.34" sevenRoots SevenSpec := by
  refine ⟨?_,⟨purify,by decide⟩,⟨{purify with verb := "pūṅ"},by decide⟩⟩
  intro q
  simp [sevenRoots,SevenSpec,applyVerb,run_forbidden,Prefix,attached_iff,krt_iff,and_assoc]

theorem root_option_contrast : threeRoots censure = true ∧ restored censure = false := by decide

theorem lexical_veto (q : Verbal) (h : sevenRoots q = true) : primary q = false := by
  have keep := ((exactSeven.iff_spec q).mp h).2.2.2.2
  have target := ((exactSeven.iff_spec q).mp h).1.1.2.2.2
  rw [Bool.eq_false_iff]
  intro hp
  have changed := ((exactPrimary.iff_spec q).mp hp).2.2
  simp [Keeps,Changes,target,lit] at keep changed
  rw [keep] at changed
  simp at changed


end Panini.Certified.ClusterChanges
