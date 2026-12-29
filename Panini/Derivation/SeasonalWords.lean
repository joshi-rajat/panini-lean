import Panini.Batch.B003
import Panini.Batch.B077
import Panini.Batch.B080
import Panini.Batch.B131
import Panini.Batch.B132
import Panini.Batch.B144
import Panini.Batch.B158
import Panini.Batch.B159
import Panini.Batch.B170
import Panini.Batch.B171
import Panini.Batch.B173
import Panini.Batch.B192
import Panini.Batch.B197
import Panini.Batch.B200
import Panini.Batch.B128

/-!
# Time expressions, optional locative retention and accent recovery

An analysed time expression and a licensed śaiṣika relation are supplied.
The seasonal reading below is the ordinary temporal relation exemplified
by something occurring at that time. With day parts its support is locative.
The independent birth test is restricted to śarad and prāvṛṣ. A missing
result excludes only this analysis. Time words outside the sample, special
vārttika forms and sentence accent are not addressed.

The procedure uses B080 for priority and extends its sample with time
denoted by the star Tiṣya. For hemanta we follow the Kāśikā on sarvatra,
retaining the regular seasonal aṇ as well as t loss and ṭhañ. For śvas
we use the śauvastika spelling given under 4.2.105. At the day boundary
6.3.17 also permits omission of the locative in the -tana branches.
The earlier B080 spelling corresponds to retaining it. We keep both.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.11.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.12.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.13.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.14.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.15.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.2.105.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.16.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.17.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.3.18.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.3.19.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.20.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.21.htm
* https://jyotisha.vedicreader.com/v/s/4.3.22
* https://sanskritvidya.com/panini/4/3/23
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.24.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.17.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.3.25.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.3.26.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.3.27.htm
-/

namespace Panini.Derivation.SeasonalWords
open Batch
open B080 (Register Referent SourceCase Plan Affix plain augmentedPair)

def iast (w : List Char) : String :=
  String.join (w.map fun c => match c with
    | 'A' => "ā" | 'I' => "ī" | 'U' => "ū" | 'f' => "ṛ"
    | 'E' => "ai" | 'O' => "au" | 'R' => "ṇ" | 'D' => "dh"
    | 'S' => "ś" | 'z' => "ṣ" | _ => String.singleton c)

inductive Part where
  | early | late
  deriving Repr, DecidableEq

def Part.front : Part → String
  | .early => "pUrv" | .late => "apar"

/-- The analysis up to pūrva/apara plus the allomorph ahna is supplied. -/
def Part.base (p : Part) : String :=
  let first := p.front ++ "a"
  let joint := B128.homogeneous p.front.data .a .short .a .short ['h']
  (B197.fill (String.mk joint) "a" (B197.compound first .ahna)).headD ""

-- connects: Panini.Batch.B128 | Panini.Batch.B197 | day_base | The homogeneous merger yields the joined body and the premerger a-final member licenses ṇ in ahna.
-- coverage: 8.4.7 | day_base | Both short-a first members allow the earlier r to affect the nasal of ahna.
-- coverage: 6.1.101 | day_base | The two input a vowels result in one ā in both day parts.
theorem day_base (p : Part) :
    B197.compound (p.front ++ "a") .ahna = ['R'] ∧
    iast p.base.data = if p = .early then "pūrvāhṇa" else "aparāhṇa" := by
  cases p <;> decide

inductive Time where
  | month | halfMonth | autumn | night | evening | tomorrow
  | junction | twilight | summer | cold | tisya
  | earlyRains | rains | spring | winter
  | sayam | ciram | prahne | prage | diva | dosa
  | part (p : Part)
  deriving Repr, DecidableEq

def Time.slp : Time → String
  | .month => "mAsa" | .halfMonth => "arDamAsa" | .autumn => "Sarad"
  | .night => "niSA" | .evening => "pradoza" | .tomorrow => "Svas"
  | .junction => "sanDivelA" | .twilight => "sanDyA" | .summer => "grIzma"
  | .cold => "SiSira" | .tisya => "tizya" | .earlyRains => "prAvfz"
  | .rains => "varzA" | .spring => "vasanta" | .winter => "hemanta"
  | .sayam => "sAyam" | .ciram => "ciram" | .prahne => "prAhRe"
  | .prage => "prage" | .diva => "divA" | .dosa => "dozA"
  | .part p => p.base

def Time.key (t : Time) := iast t.slp.data

inductive Relation where
  | during (reg : Register) (target : Referent)
  | birth (support : SourceCase) (designation : Bool)
  deriving Repr, DecidableEq

def Relation.read : Relation → B080.Reading
  | .during r x => .during r x
  | .birth c b => .born c b

def plans (t : Time) (r : Relation) : List Plan :=
  match t,r with
  | .tisya, .during .. => [plain .aN]
  | _,_ => B080.plans t.key r.read

/-- Independent prescription by class, before any affix becomes audible. -/
def temporal (r : Register) (x : Referent) : Time → List Plan
  | .month | .halfMonth => [plain .thaJ]
  | .autumn => match x with
    | .rite => [plain .thaJ]
    | .illness | .sunshine => [plain .thaJ,plain .aN]
    | .devotee | .other => [plain .aN]
  | .night | .evening => [plain .thaJ, plain .aN]
  | .tomorrow => [⟨.thaJ,.tuT⟩, plain .tyap] ++ augmentedPair
  | .junction | .twilight | .summer | .cold | .tisya => [plain .aN]
  | .earlyRains => [plain .eNya]
  | .rains => [plain (if r = .vedic then .thaJ else .thaK)]
  | .spring => [plain (if r = .vedic then .thaJ else .aN)]
  | .winter => [plain .thaJ, ⟨.aN,.dropT⟩, plain .aN]
  | .part _ => augmentedPair ++ [plain .thaJ]
  | _ => augmentedPair

-- coverage: 4.3.11 | temporal_eq | Two month bases take ṭhañ, also available as the unaugmented day-part option.
-- coverage: 4.3.12 | temporal_eq | The śrāddha rite alone forces ṭhañ on śarad in the temporal domain.
-- coverage: 4.3.13 | temporal_eq | Autumn illness and sunshine also retain aṇ, while a devotee has only aṇ.
-- coverage: 4.3.14 | temporal_eq | Both night and early evening give the ṭhañ and aṇ alternatives independently of referent.
-- coverage: 4.3.17 | temporal_eq | Temporal prāvṛṣ has eṇya instead of the seasonal aṇ.
-- coverage: 4.3.20 | temporal_eq | Spring changes from aṇ to ṭhañ precisely under Vedic usage.
-- coverage: 4.3.21 | temporal_eq | Winter has ṭhañ even in ordinary speech on the adopted sarvatra reading.
theorem temporal_eq (t : Time) (r : Register) (x : Referent) :
    plans t (.during r x) = temporal r x t := by
  cases t with
  | part p => cases p <;> rfl
  | autumn => cases x <;> rfl
  | spring => cases r <;> rfl
  | _ => rfl

def birth (t : Time) (named : Bool) : List Plan :=
  match t with
  | .autumn => [plain (if named then .vuJ else .aN)]
  | .earlyRains => [plain .thaP]
  | _ => []

-- coverage: 4.3.25 | birth_eq | Only locative birth is admitted for the two birth examples within the time sample.
theorem birth_eq (t : Time) (c : SourceCase) (b : Bool) :
    plans t (.birth c b) = if c = .locative then birth t b else [] := by
  cases c with
  | locative =>
    cases t with
    | part p => cases p <;> rfl
    | autumn => cases b <;> rfl
    | _ => rfl
  | _ => cases t <;> rfl


/-! ## Realize the selected edits

The nonvocalic markers are supplied by the technical affix. Ṭyu and ṭyul
share the nasal yu representation. The substitution for yu or ṭh precedes
tuṭ. We display the homorganic n spelling at the m+t boundary of sāyam and
ciram. This chooses the assimilated spelling in a final-anusvāra analysis.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.3.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.1.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.149.htm
* https://ashtadhyayi.com/sutraani/4/3/23
-/

def mark : Affix → B170.Marker
  | .aN => .nit | .thaJ | .vuJ => .nyit | .thaK => .kit
  | _ => .plain

def regularBase (t : Time) (p : Plan) : String :=
  let raw := if t = .tisya then B158.yEdit .lexical (.tad .lunarTime) t.slp.data else t.slp.data
  let graded := B170.strengthen (.taddhita (mark p.affix) (t == .tomorrow)) raw
  let body := B158.aiEdit (.tad .other) graded
  if p.edit = .dropT ∧ body.getLast? = some 't'
    then String.mk body.dropLast else String.mk body

def replace (w : String) : Affix → List Char
  | .aN => ['a']
  | .thaJ | .thaK | .thaP => B173.thaSuffix w "" ['W','a']
  | .eNya => "eRya".data
  | .tyap => "tya".data
  | .tyu | .tyuL => B159.glideAffix true "yu".data
  | .vuJ => B159.glideAffix true "vu".data
  | _ => []

def tuT : B003.Script := [.sound "t", .it "ṭ"]

def ending (t : Time) (p : Plan) : String :=
  let tail := replace t.slp p.affix
  if p.edit = .tuT then String.join ((B003.edge (tail.map String.singleton) tuT).getD [])
  else String.mk tail

def tana : Affix → Bool
  | .tyu | .tyuL => true
  | _ => false

/-- Test both nasal changes at the actual t onset of the augmented suffix. -/
def contact (s right : String) : String :=
  match s.data.reverse, right.data with
  | 'm' :: rev, 't' :: _ =>
    let nasal := B192.nasals B192.ordinary [] .labial (.stop .dental .tenuis) []
    if .anusvara ∈ nasal ∧ B200.Segment.bare .n ∈ B200.parasavarna .anusvara .t true
    then String.mk (rev.reverse ++ ['n']) else s
  | _, _ => s

inductive Slot where
  | normal | locative | suppressed
  deriving Repr, DecidableEq

def slots (t : Time) (p : Plan) : List Slot :=
  match t with
  | .part _ =>
    if tana p.affix then
      (B144.slots .locative t.key (some (ending t p))).map fun v =>
        if v.isSome then .locative else .suppressed
    else [.normal]
  | _ => [.normal]

def left (t : Time) (p : Plan) (slot : Slot) : String :=
  if tana p.affix then
    let hidden := if slot = .locative then some B144.Sup.locative else none
    contact (B144.readFirst t.slp hidden) (ending t p)
  else regularBase t p

structure Analysis where
  plan : Plan
  slot : Slot
  deriving Repr, DecidableEq

def analyses (t : Time) (r : Relation) : List Analysis :=
  (plans t r).flatMap fun p => (slots t p).map (Analysis.mk p)

def spelling (t : Time) (a : Analysis) :=
  iast ((left t a.plan a.slot).data ++ (ending t a.plan).data)

def forms (t : Time) (r : Relation) :=
  ((analyses t r).map (spelling t)).eraseDups

theorem analyses_iff (t : Time) (r : Relation) (p : Plan) (s : Slot) :
    ⟨p,s⟩ ∈ analyses t r ↔ p ∈ plans t r ∧ s ∈ slots t p := by
  simp [analyses]

/-- The first slot on each path selects the retained locative when
possible, agreeing with the earlier example spelling. -/
def first (t : Time) (r : Relation) : List String :=
  ((plans t r).map fun p => spelling t ⟨p, (slots t p).headD .normal⟩).eraseDups

-- connects: Panini.Batch.B080 | Panini.Batch.B170 | spelling_agreement | Affix-conditioned grade in SLP1 recovers B080's IAST results in all common temporal readings.
-- connects: Panini.Batch.B080 | Panini.Batch.B144 | spelling_agreement | Choosing retention first yields the earlier day-part spelling before -tana.
-- connects: Panini.Batch.B080 | Panini.Batch.B173 | spelling_agreement | The distinct ṭh affixes on rains and other times receive the same ik substitution.
-- coverage: 7.2.117 | spelling_agreement | Seasonal aṇ and month ṭhañ undergo first-vowel grade on this inventory.
-- coverage: 7.3.50 | spelling_agreement | All temporal ṭh affixes in the sample acquire ik before any tuṭ.
theorem spelling_agreement (t : Time) (r : Register) (x : Referent) (ht : t ≠ .tisya) :
    first t (.during r x) = B080.forms t.key (.during r x) := by
  cases t with
  | tisya => contradiction
  | part p => cases p <;> rfl
  | autumn => cases x <;> rfl
  | spring | rains => cases r <;> rfl
  | _ => rfl

-- connects: Panini.Batch.B080 | Panini.Batch.B158 | seasonal | Tiṣya extends the seasonal aṇ domain with the lexical y deletion and the normal loss of final a.
-- coverage: 4.3.16 | seasonal | Two sandhivelādi bases, two seasons and time named by Tiṣya give aṇ derivatives.
-- coverage: 6.4.149 | seasonal | Only the represented star Tiṣya takes the special y edit, in contrast to sandhyā.
theorem seasonal (r : Register) (x : Referent) :
    [Time.junction, .twilight, .summer, .cold, .tisya].map
      (fun t => forms t (.during r x)) =
      [["sāndhivela"], ["sāndhya"], ["graiṣma"], ["śaiśira"], ["taiṣa"]] ∧
    regularBase .tisya (plain .aN) = "tEz" := ⟨rfl,rfl⟩

-- connects: Panini.Batch.B080 | Panini.Batch.B159 | birth_contrast | The naming test selects nasal vu before aka expansion and blocks the usual aṇ.
-- coverage: 4.3.26 | birth_contrast | Birth with locative prāvṛṣ gives ṭhap and excludes the temporal eṇya.
-- coverage: 4.3.27 | birth_contrast | Autumn birth gets vuñ for a designation and otherwise stays with aṇ.
theorem birth_contrast (b : Bool) (r : Register) (x : Referent) :
    forms .earlyRains (.during r x) = ["prāvṛṣeṇya"] ∧
    forms .earlyRains (.birth .locative b) = ["prāvṛṣika"] ∧
    forms .autumn (.birth .locative b) = [if b then "śāradaka" else "śārada"] := by
  cases b <;> exact ⟨rfl,rfl,rfl⟩


-- connects: Panini.Batch.B077 | Panini.Batch.B080 | tomorrow | Adding the augmented ṭhañ outcome to the earlier adverb options yields the three śvas stems.
-- connects: Panini.Batch.B170 | Panini.Batch.B173 | tomorrow | Ordinary substitution at initial ṭh together with the pre-v glide treatment gives śauvastika.
-- coverage: 4.2.105 | tomorrow | Optional tyap remains available on śvas with -tana on the other path of the earlier rule.
-- coverage: 4.3.15 | tomorrow | The extra ṭhañ of śvas has tuṭ alone among the ṭhañ paths for this base.
-- coverage: 7.3.3 | tomorrow | Śvas before the marked ṭhañ receives au before v and preserves the following a.
theorem tomorrow (r : Register) (x : Referent) :
    forms .tomorrow (.during r x) =
      "śauvastika" :: (B077.adverbForms (.simple "Svas")).map (fun s => iast s.data) ∧
    regularBase .tomorrow ⟨.thaJ,.tuT⟩ = "SOvas" ∧
    ending .tomorrow ⟨.thaJ,.tuT⟩ = "tika" ∧
    forms .tomorrow (.during r x) = ["śauvastika","śvastya","śvastana"] :=
  ⟨rfl,rfl,rfl,rfl⟩

-- connects: Panini.Batch.B003 | Panini.Batch.B159 | ordering | The ṭ-marked augment precedes ana after yu substitution. Reversing the steps prevents that substitution.
-- coverage: 7.1.1 | ordering | Both ṭyu and ṭyul expand nasal yu to ana before augmentation.
-- coverage: 1.1.46 | ordering | The t of tuṭ occupies the left edge of the expanded affix.
theorem ordering (t : Time) :
    ending t ⟨.tyu,.tuT⟩ = "tana" ∧ ending t ⟨.tyuL,.tuT⟩ = "tana" ∧
    B159.glideAffix true (String.join ((B003.edge ["y","u"] tuT).getD [])).data =
      "tyu".data := ⟨rfl,rfl,rfl⟩

-- connects: Panini.Batch.B192 | Panini.Batch.B200 | evening_contact | The m at the given pada edge becomes anusvāra and the homorganic option before t is dental.
-- coverage: 8.3.23 | evening_contact | The supplied final m gives anusvāra before the augmented t onset.
-- coverage: 8.4.58 | evening_contact | The chosen homorganic continuation of anusvāra before t is n.
theorem evening_contact :
    B192.nasals B192.ordinary [] .labial (.stop .dental .tenuis) [] = [.anusvara] ∧
    B200.parasavarna .anusvara .t true = [.anusvara,.bare .n] ∧
    contact "sAyam" "tana" = "sAyan" ∧ contact "ciram" "tana" = "ciran" ∧
    contact "sAyam" "ana" = "sAyam" := by decide

-- connects: Panini.Batch.B080 | Panini.Batch.B158 | winter | After loss of final a the optional t deletion distinguishes the two aṇ histories from ṭhañ.
-- coverage: 4.3.22 | winter | Retaining or dropping t with aṇ gives haimanta and haimana, with no ṭhañ path to haimanika.
theorem winter (r : Register) (x : Referent) :
    forms .winter (.during r x) = ["haimantika","haimana","haimanta"] ∧
    (analyses .winter (.during r x)).map (fun a => (a.plan.affix, a.plan.edit)) =
      [(.thaJ,.keep),(.aN,.dropT),(.aN,.keep)] := ⟨rfl,rfl⟩

def dayTable : Part → List String
  | .early => ["pūrvāhṇetana", "pūrvāhṇatana", "paurvāhṇika"]
  | .late => ["aparāhṇetana", "aparāhṇatana", "āparāhṇika"]

-- connects: Panini.Batch.B080 | Panini.Batch.B144 | day_options | The pair of tuṭ histories multiplies by two locative treatments while ṭhañ remains single.
-- connects: Panini.Batch.B197 | Panini.Batch.B144 | day_options | The actual ṇ-containing time word licenses both locative treatments before -tana.
-- coverage: 4.3.24 | day_options | Each half of the day has two augmented -tana histories and one ordinary ṭhañ option.
-- coverage: 6.3.17 | day_options | Both ṭyu and ṭyul allow retention of locative e or suppression leaving a.
theorem day_options (p : Part) (r : Register) (x : Referent) :
    analyses (.part p) (.during r x) =
      [⟨⟨.tyu,.tuT⟩,.locative⟩, ⟨⟨.tyu,.tuT⟩,.suppressed⟩,
       ⟨⟨.tyuL,.tuT⟩,.locative⟩, ⟨⟨.tyuL,.tuT⟩,.suppressed⟩,
       ⟨plain .thaJ,.normal⟩] ∧
    forms (.part p) (.during r x) = dayTable p ∧
    ((B144.firstForms .locative (Time.part p).key "tana").map (· ++ "tana")) =
      (dayTable p).take 2 := by
  cases p <;> exact ⟨rfl,rfl,rfl⟩

/-! ## Pitch as a diagnostic

We mark independent udātta only on the represented ṭhak, ṭhañ, ṭyu and
ṭyul paths. None means that the diagnostic was not computed. A low site
here lacks independent accent. No dependent svarita is predicted.
The calculation counts vowels of the surviving left and right portions
in SLP1 so a diphthong occupies just one site.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.165.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.193.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.197.htm
* https://sanskritvidya.com/panini/4/3/23
-/

def fromTrace (xs : B131.Trace) : B132.Pattern :=
  xs.map fun v => if v.2 then .udatta else .low

def pitch (t : Time) (a : Analysis) : Option B132.Pattern :=
  let l := left t a.plan a.slot
  let r := ending t a.plan
  match a.plan.affix with
  | .thaJ | .thaK =>
    let marker := if a.plan.affix = .thaJ then B131.It.nya else .k
    (B131.marked .taddhita [marker] (B131.nuclei l) (B131.nuclei r)).map fromTrace
  | .tyu | .tyuL =>
    let cit := if a.plan.affix = .tyu then "wyu" else "wyul"
    some (B132.byMarker (B132.nuclei l - 1) (B132.nuclei r) cit)
  | _ => none

def observe (t : Time) (a : Analysis) := (spelling t a, pitch t a)

def readings (t : Time) (r : Relation) := (analyses t r).map (observe t)

-- connects: Panini.Batch.B080 | Panini.Batch.B131 | rains | The ṭhak to ṭhañ switch moves the peak in the same vārṣika spelling.
-- coverage: 4.3.18 | rains | Ordinary seasonal varṣā takes ṭhak with a final peak.
-- coverage: 4.3.19 | rains | Vedic varṣā takes ṭhañ, changing the peak to the initial vowel.
-- coverage: 6.1.165 | rains | The k marker moves the independent udātta to the final a.
-- coverage: 6.1.197 | rains | The ñ marker puts the independent udātta on the initial ā.
theorem rains (r : Register) (x : Referent) :
    readings .rains (.during r x) =
      [("vārṣika", some (if r = .vedic then B132.acute 0 2 else B132.acute 2 0))] ∧
    (readings .rains (.during r x) = readings .rains (.during .ordinary x) ↔
       r = .ordinary) := by
  cases r with
  | ordinary => exact ⟨rfl, iff_of_true rfl rfl⟩
  | vedic =>
    refine ⟨rfl, iff_of_false ?_ (by decide)⟩
    change [("vārṣika", some (B132.acute 0 2))] ≠ [("vārṣika", some (B132.acute 2 0))]
    decide

def fixed : List Time := [.sayam,.ciram,.prahne,.prage,.diva,.dosa]

-- connects: Panini.Batch.B080 | Panini.Batch.B132 | two_peaks | The same -tana spelling has two pitch patterns selected by the surviving marker analysis.
-- coverage: 4.3.23 | two_peaks | Both suffixed paths are live for the four prescribed forms and the sampled indeclinables divā and doṣā.
-- coverage: 6.1.193 | two_peaks | The l marker puts the peak on the final base vowel, one position before the unmarked -tana peak.
theorem two_peaks (t : Time) (ht : t ∈ fixed) (r : Register) (x : Referent) :
    let word := B080.beforeTana t.key ++ "tana"
    let n := B132.nuclei t.slp
    readings t (.during r x) =
      [(word, some (B132.acute n 1)), (word, some (B132.acute (n-1) 2))] ∧
    B132.acute n 1 ≠ B132.acute (n-1) 2 := by
  simp only [fixed, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, by decide⟩

/-! ## Inverse without the original time, register or referent

For a finite search, a single autumn illness witness already includes
the rite and the nonrite affix possibilities. Outside autumn that
parameter has no effect. Supplement it with the other register only
where needed, and with the two birth exceptions. Reconstruct a possible
grammatical history, without claiming the event itself is determined.
-/

def additional : Time → List Relation
  | .rains | .spring => [.during .vedic .other]
  | .autumn | .earlyRains => [.birth .locative true]
  | _ => []

def candidates (t : Time) :=
  plans t (.during .ordinary .illness) ++ (additional t).flatMap (plans t)

theorem covers (t : Time) (r : Relation) (p : Plan) (h : p ∈ plans t r) :
    p ∈ candidates t := by
  unfold candidates
  rw [temporal_eq]
  cases r with
  | during reg x =>
    rw [temporal_eq] at h
    cases t with
    | autumn =>
      apply List.mem_append_left
      cases x <;> simp [temporal] at h ⊢ <;> simp_all
    | spring | rains =>
      cases reg
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨.during .vedic .other, by decide, h⟩)
    | _ => exact List.mem_append_left _ h
  | birth c b =>
    rw [birth_eq] at h
    split at h
    · cases t with
      | autumn =>
        cases b
        · apply List.mem_append_left
          simp [birth] at h
          simp [temporal,h]
        · exact List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨.birth .locative true, by decide, h⟩)
      | earlyRains =>
        exact List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨.birth .locative true, by decide, h⟩)
      | _ => contradiction
    · contradiction

theorem candidate_iff (t : Time) (p : Plan) :
    p ∈ candidates t ↔ ∃ r, p ∈ plans t r := by
  constructor
  · intro h
    rcases List.mem_append.mp h with he | he
    · exact ⟨_,he⟩
    · obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp he
      exact ⟨r,hr⟩
  · rintro ⟨r,h⟩
    exact covers t r p h

def times : List Time :=
  [.month, .halfMonth, .autumn, .night, .evening, .tomorrow, .junction,
   .twilight, .summer, .cold, .tisya, .earlyRains, .rains, .spring, .winter,
   .sayam, .ciram, .prahne, .prage, .diva, .dosa, .part .early, .part .late]

theorem all_times (t : Time) : t ∈ times := by
  cases t with
  | part p => cases p <;> decide
  | _ => decide

def histories : List (Time × Analysis) :=
  times.flatMap fun t => (candidates t).flatMap fun p =>
    (slots t p).map fun s => (t,⟨p,s⟩)

theorem histories_iff (t : Time) (a : Analysis) :
    (t,a) ∈ histories ↔ ∃ r, a ∈ analyses t r := by
  rcases a with ⟨p,s⟩
  simp only [histories,List.mem_flatMap,List.mem_map,analyses_iff]
  constructor
  · rintro ⟨_,_,_,hp,_,hs,e⟩
    cases e
    obtain ⟨r,hr⟩ := (candidate_iff _ _).mp hp
    exact ⟨r,hr,hs⟩
  · rintro ⟨r,hp,hs⟩
    exact ⟨t,all_times t,p,covers t r p hp,s,hs,rfl⟩

def unmarked (w : String) :=
  histories.filter fun h => spelling h.1 h.2 == w

/-- Absence of supplied pitch performs a spelling-only search. -/
def recover (w : String) (tones : Option B132.Pattern) :=
  if tones.isNone then unmarked w
  else (unmarked w).filter fun h => pitch h.1 h.2 == tones

theorem unmarked_iff (t : Time) (a : Analysis) (w : String) :
    (t,a) ∈ unmarked w ↔ (∃ r, a ∈ analyses t r) ∧ spelling t a = w := by
  simp [unmarked,histories_iff]

def signature (h : Time × Analysis) := observe h.1 h.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem distinguished : (histories.map signature).Nodup := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem plain_certificate :
    histories.all (fun h => !(pitch h.1 h.2).isNone ||
      unmarked (spelling h.1 h.2) == [h]) = true := by decide +kernel

private theorem singleton_filter {α β : Type} [DecidableEq β] (f : α → β)
    (xs : List α) (x : α) (hn : (xs.map f).Nodup) (hx : x ∈ xs) :
    xs.filter (fun y => f y == f x) = [x] := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨h, h'⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hx with rfl | ht
    · rw [List.filter_cons_of_pos (by simp)]
      congr 1
      apply List.filter_eq_nil_iff.mpr
      intro z hz he
      exact h (List.mem_map.mpr ⟨z,hz,eq_of_beq he⟩)
    · rw [List.filter_cons_of_neg, ih h' ht]
      intro he
      exact h (List.mem_map.mpr ⟨x,ht,(eq_of_beq he).symm⟩)

-- connects: Panini.Batch.B131 | Panini.Batch.B132 | recovery | The two pitch mechanisms together distinguish the register and -tana collisions in the full sample of suffix histories.
-- connects: Panini.Batch.B080 | Panini.Batch.B144 | recovery | Inverting any generated reading recovers the actual optional locative treatment as well as the lexical plan.
theorem recovery (t : Time) (r : Relation) (a : Analysis) (h : a ∈ analyses t r) :
    recover (spelling t a) (pitch t a) = [(t,a)] := by
  have x := (histories_iff t a).mpr ⟨r,h⟩
  have y := singleton_filter signature histories (t,a) distinguished x
  unfold recover
  split
  · rename_i he
    have z := List.all_eq_true.mp plain_certificate _ x
    simpa [he] using z
  unfold unmarked
  rw [List.filter_filter, ← y]
  apply List.filter_congr
  intro i _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, beq_iff_eq, signature, observe, Prod.mk.injEq]
  exact and_comm

/-- Even with a successful recovery the referent can remain undetermined.
Check the source predicates again when interpreting an autumn reading. -/
theorem autumn_ambiguity (r : Register) (x : Referent) :
    (⟨plain .thaJ,.normal⟩ ∈ analyses .autumn (.during r x) ↔
      x = .rite ∨ x = .illness ∨ x = .sunshine) ∧
    (⟨plain .aN,.normal⟩ ∈ analyses .autumn (.during r x) ↔ x ≠ .rite) ∧
    readings .autumn (.during r .illness) = readings .autumn (.during r .sunshine) := by
  refine ⟨?_,?_,rfl⟩ <;> rw [analyses_iff,temporal_eq] <;>
    cases x <;> cases r <;> decide

set_option maxRecDepth 4096 in
theorem recovery_examples :
    unmarked "vārṣika" =
      [(.rains, ⟨plain .thaK,.normal⟩), (.rains, ⟨plain .thaJ,.normal⟩)] ∧
    recover "vārṣika" (some (B132.acute 0 2)) = [(.rains, ⟨plain .thaJ,.normal⟩)] ∧
    recover "vārṣika" (some (B132.acute 1 1)) = [] ∧
    unmarked "pūrvāhṇatana" =
      [(.part .early, ⟨⟨.tyu,.tuT⟩,.suppressed⟩),
       (.part .early, ⟨⟨.tyuL,.tuT⟩,.suppressed⟩)] ∧
    unmarked "haimanika" = [] ∧ unmarked "śauvasika" = [] := by decide +kernel

example :
    forms .autumn (.birth .genitive true) = [] ∧
    forms .earlyRains (.birth .ablative false) = [] ∧
    forms .spring (.during .vedic .other) = ["vāsantika"] ∧
    forms .spring (.during .ordinary .other) = ["vāsanta"] ∧
    forms .night (.during .ordinary .other) = ["naiśika", "naiśa"] ∧
    forms .halfMonth (.during .ordinary .other) = ["ārdhamāsika"] := by decide

end Panini.Derivation.SeasonalWords
