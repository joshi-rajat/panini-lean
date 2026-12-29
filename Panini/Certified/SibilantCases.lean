import Panini.RuleExact
import Panini.Certified.SibilantLimits

/-!
# The inherited conditions and special cases of 8.3

We follow the Kāśikā (Puṣpā edition, URL below), matching sūtra text to
the pinned numbering. This edition folds 99 and 100 into 98 and reduces
later numbers by two. Local grants are tested at their own step. An
exception or a later prohibition is a separate proposal unless expressly
combined here. In particular an inherited condition is not sufficient to
derive a form without a receiving prescription.

`Site` retains the entire focused sound window through the change. These
windows need not be entire words. Entry identities, segment boundaries,
derivational dependencies and senses come from the morphological analysis.
-/

namespace Panini.Certified.SibilantCases

open Retroflexion (Site Letter lit Input Result change change_iff block block_iff
  allow allow_iff Both sharp dental governs Governs governs_iff cause Cause cause_iff
  intervenes Intervenes)

/-! ## Inherited operations and conditioning classes

The default of 55 ends at the end of this pāda. The source of the
operation comes from the dependent prescription, normally s by 56 and
dh at the two dhvam prescriptions. This is the affirmative template,
before the changes to finality, modality or polarity of particular rules.
-/

structure Scope where
  number : Nat
  site : Site

def retro (q : Scope) :=
  decide (55 < q.number) && decide (q.number < 120) &&
    (if [78,79].contains q.number then
      Retroflexion.test q.site true .dh .«ḍh» .must
     else change q.site true)

def RetroSpec (q : Scope) :=
  56 ≤ q.number ∧ q.number ≤ 119 ∧
  ((q.number = 78 ∨ q.number = 79) → Input q.site .dh ∧ Result q.site .«ḍh») ∧
  (q.number ≠ 78 → q.number ≠ 79 → Input q.site .s ∧ Result q.site .«ṣ»)

private def dhvam : Site :=
  {focus := lit .dh,after := [lit .v,lit .a,lit .m],
   out := [lit .«ḍh»,lit .v,lit .a,lit .m]}

-- coverage: 8.3.55 | exactRetro | Default operation through the end of 8.3, preserving the whole window and excluding a pada-final target.
-- reading: 8.3.55 | exactRetro | Kāśikā affirmative template before narrower conditions and overrides, with ḍh at 78 and 79 and ṣ elsewhere. | Index in this pāda, receiving prescription's focus, saṃhitā, boundary and proposed local result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactRetro : RuleExact "8.3.55" retro RetroSpec := by
  refine ⟨?_,⟨⟨78,dhvam⟩,by decide⟩,⟨⟨59,{sharp with padaFinal := true}⟩,by decide⟩⟩
  intro q
  have up : q.number < 120 ↔ q.number ≤ 119 := by omega
  have lo : 55 < q.number ↔ 56 ≤ q.number := by omega
  by_cases f : q.number = 78 <;> by_cases g : q.number = 79 <;>
    simp [retro,RetroSpec,up,lo,f,g,List.contains_iff_mem,change_iff,Retroflexion.test,
      Retroflexion.options,Input,Result,and_assoc]

/-- Classify the immediately governing sound. The second ṇ of the
Śivasūtras includes ha, ya, va, ra, la. Long and prolonged sounds use
their base, whereas num or an actual visarga have no such base. -/
inductive Group where | iN | ku
  deriving DecidableEq

def identify (x : Letter) : Option Group := do
  let sym ← Retroflexion.base x
  if (decode .i 6).contains sym then return .iN
  if Retroflexion.velars.contains sym then return .ku
  none

def member (q : Letter × Group) := identify q.1 == some q.2

def Classifies (q : Letter × Group) :=
  ∃ z, Retroflexion.base q.1 = some z ∧
    ((q.2 = .iN ∧ z ∈ [Sound.i,.u,.«ṛ»,.«ḷ»,.e,.o,.ai,.au,.h,.y,.v,.r,.l]) ∨
     (q.2 = .ku ∧ z ∈ [Sound.k,.kh,.g,.gh,.«ṅ»]))

-- coverage: 8.3.57 | exactClass | Classify all governing sounds under the two arms of the iṇ-ku heading.
-- reading: 8.3.57 | exactClass | Kāśikā and the gīrṣu example require the second ṇ. Ku designates the whole velar stop class. | Focused conditioning sound including quantity and proposed class. Mediation by an intervening sound is tested separately. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactClass : RuleExact "8.3.57" member Classifies := by
  refine ⟨?_,⟨(.simple .ii,.iN),by decide⟩,⟨(lit .a,.iN),by decide⟩⟩
  rintro ⟨x,g⟩
  simp only [member,Classifies,identify,beq_iff_eq]
  cases Retroflexion.base x with
  | none => simp
  | some sym =>
    simp
    cases sym <;> cases g <;> decide

def throughGap (q : Site) := change q (governs q.before.reverse)

def ThroughGapSpec (q : Site) :=
  Input q .s ∧ Governs q.before.reverse ∧ Result q .«ṣ»

def after (xs : List Letter) (z : Sound := .«ṣ») : Site :=
  {before := xs,out := xs ++ [lit z]}

-- coverage: 8.3.58 | exactGap | The inherited ṣ operation reaches an adjacent s or crosses one num, visarga or śar, excluding combined gaps.
-- reading: 8.3.58 | exactGap | Kāśikā takes api inclusively and distributes vyavāya individually. The receiving rule still contributes its own guard. | Whole relevant left window with num identified by provenance, site and proposed result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactGap : RuleExact "8.3.58" throughGap ThroughGapSpec := by
  refine ⟨?_,⟨after [.simple .ii,.num],by decide⟩,
    ⟨after [lit .i,.num,lit .s],by decide⟩⟩
  intro q
  simp [throughGap,ThroughGapSpec,change_iff,governs_iff]



/-!
## The nested scopes from 63 through 71

The same lexical and prefix analysis drives both headings and all
the receiving prescriptions. The first five entries of 65 precede
sthā. The remaining six begin the narrower abhyāsa range. Both
ranges end *before* sita in 70. In particular sev is in both.

Use the root identifications of the Kāśikā, with Bālamanoramā on
65, 67, 70. The finite citations identify the entries, as in the
Prauḍhamanoramā reading reported on 65. Senaya is the denominative,
sedh the śap entry rather than sidhyati, stanbh the root with
inherent nasal rather than stabh plus num. Sita and saya here are
respectively kta and the a nominal of ṣiñ in binding. Suṭ is the
augment, not another string in su. Stu and svañj occur twice.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.65.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.67.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.70.htm

The prefix window gives the sounds of the conditioning preverb,
through its right edge but before the designated intervening material.
This keeps the phonological test local to the prefix. The owner indices
exclude a prefix associated with a different verb even within the same
word. Gap elements name grammatical pieces of this verb. An unrelated
augment or copy counts as intervening. The queried position is either
in the principal component or in the copy itself.
-/

open Retroflexion (Gap Preverb)

inductive Component where
  | sunoti | suvati | syati | stu | stobh
  | stha | senaya | sedh | sic | sanj | svanj
  | sad | stanbh | svan | sev
  | sita | saya | siv | sah | sut
  | sidhDiv | stabhNum | other
  deriving DecidableEq

inductive Sense where | support | near | eatNoisily | other
  deriving DecidableEq

structure Verbal where
  site : Site := sharp
  prep : Preverb
  edge : List Letter
  upasarga : Bool := true
  owner : Nat := 0
  host : Nat := 0
  item : Component
  sense : Sense := .other
  gap : List Gap := []
  atCopy : Bool := false
  index : Nat := 0

def linked (q : Verbal) := q.upasarga && q.owner == q.host && q.index == 0

def Linked (q : Verbal) := q.upasarga = true ∧ q.owner = q.host ∧ q.index = 0

theorem linked_iff (q : Verbal) : linked q = true ↔ Linked q := by
  simp [linked,Linked,and_assoc]

def earlier : List Component := [.sunoti,.suvati,.syati,.stu,.stobh]
def later : List Component := [.stha,.senaya,.sedh,.sic,.sanj,.svanj]
def lastFive : List Component := [.siv,.sah,.sut,.stu,.svanj]

def Earlier (x : Component) :=
  x = .sunoti ∨ x = .suvati ∨ x = .syati ∨ x = .stu ∨ x = .stobh

def Later (x : Component) :=
  x = .stha ∨ x = .senaya ∨ x = .sedh ∨ x = .sic ∨ x = .sanj ∨ x = .svanj

def LastFive (x : Component) :=
  x = .siv ∨ x = .sah ∨ x = .sut ∨ x = .stu ∨ x = .svanj

def three (q : Verbal) := [Preverb.pari,.ni,.vi].contains q.prep
def Three (q : Verbal) := q.prep = .pari ∨ q.prep = .ni ∨ q.prep = .vi

def fromPrefix (q : Verbal) := governs q.edge.reverse
def FromPrefix (q : Verbal) := Governs q.edge.reverse

/-- Before considering 64. The empty and aṭ-only paths end at the
principal component. -/
def basic (q : Verbal) := !q.atCopy && [[],[Gap.augmentA]].contains q.gap
def Basic (q : Verbal) := q.atCopy = false ∧ (q.gap = [] ∨ q.gap = [.augmentA])

/-- For the copy itself there is no *other* reduplicant in the gap.
For the root, the intervening copy follows any augment. Cf. the
special prohibition with both pieces in 8.3.116. -/
def repeated (q : Verbal) :=
  let tail := if q.atCopy then [] else [Gap.copy]
  [tail,Gap.augmentA :: tail].contains q.gap

def Repeated (q : Verbal) :=
  (q.atCopy = true ∧ (q.gap = [] ∨ q.gap = [.augmentA])) ∨
  (q.atCopy = false ∧ (q.gap = [.copy] ∨ q.gap = [.augmentA,.copy]))

def full (q : Verbal) := basic q || repeated q
def Full (q : Verbal) := Basic q ∨ Repeated q

theorem basic_iff (q : Verbal) : basic q = true ↔ Basic q := by
  simp [basic,Basic,List.contains_iff_mem]

theorem repeated_iff (q : Verbal) : repeated q = true ↔ Repeated q := by
  cases h : q.atCopy <;> simp [repeated,Repeated,h,List.contains_iff_mem]

theorem full_iff (q : Verbal) : full q = true ↔ Full q := by
  simp [full,Full,basic_iff,repeated_iff]

def initialGroup (q : Verbal) :=
  fromPrefix q && (earlier ++ later).contains q.item

def InitialGroup (q : Verbal) :=
  FromPrefix q ∧ (Earlier q.item ∨ Later q.item)

def sit (q : Verbal) := fromPrefix q && q.item == .sad && q.prep != .prati
def SitSpec (q : Verbal) := FromPrefix q ∧ q.item = .sad ∧ q.prep ≠ .prati

def propUp (q : Verbal) := fromPrefix q && q.item == .stanbh
def PropUpSpec (q : Verbal) := FromPrefix q ∧ q.item = .stanbh

def leanOn (q : Verbal) :=
  q.prep == .ava && q.item == .stanbh && [Sense.support,.near].contains q.sense
def LeanOnSpec (q : Verbal) :=
  q.prep = .ava ∧ q.item = .stanbh ∧ (q.sense = .support ∨ q.sense = .near)

def eat (q : Verbal) :=
  [Preverb.vi,.ava].contains q.prep && q.item == .svan && q.sense == .eatNoisily
def EatSpec (q : Verbal) :=
  (q.prep = .vi ∨ q.prep = .ava) ∧ q.item = .svan ∧ q.sense = .eatNoisily

def serve (q : Verbal) := three q && q.item == .sev
def ServeSpec (q : Verbal) := Three q ∧ q.item = .sev

theorem three_iff (q : Verbal) : three q = true ↔ Three q := by
  simp [three,Three,List.contains_iff_mem]

theorem initial_iff (q : Verbal) : initialGroup q = true ↔ InitialGroup q := by
  simp only [initialGroup,InitialGroup,Bool.and_eq_true,fromPrefix,FromPrefix,governs_iff,
    List.contains_iff_mem,List.mem_append]
  simp [earlier,later,Earlier,Later]

theorem sit_iff (q : Verbal) : sit q = true ↔ SitSpec q := by
  simp [sit,SitSpec,fromPrefix,FromPrefix,governs_iff,and_assoc]

theorem propUp_iff (q : Verbal) : propUp q = true ↔ PropUpSpec q := by
  simp [propUp,PropUpSpec,fromPrefix,FromPrefix,governs_iff]

theorem leanOn_iff (q : Verbal) : leanOn q = true ↔ LeanOnSpec q := by
  simp [leanOn,LeanOnSpec,List.contains_iff_mem,and_assoc]

theorem eat_iff (q : Verbal) : eat q = true ↔ EatSpec q := by
  simp [eat,EatSpec,List.contains_iff_mem,and_assoc]

theorem serve_iff (q : Verbal) : serve q = true ↔ ServeSpec q := by
  simp [serve,ServeSpec,three_iff]

def beforeSita (q : Verbal) :=
  initialGroup q || sit q || propUp q || leanOn q || eat q || serve q

def BeforeSita (q : Verbal) :=
  InitialGroup q ∨ SitSpec q ∨ PropUpSpec q ∨ LeanOnSpec q ∨ EatSpec q ∨ ServeSpec q

theorem before_iff (q : Verbal) : beforeSita q = true ↔ BeforeSita q := by
  simp [beforeSita,BeforeSita,initial_iff,sit_iff,propUp_iff,leanOn_iff,eat_iff,serve_iff,or_assoc]


def reachA (q : Verbal) :=
  change q.site (linked q && beforeSita q && basic q)

def ReachASpec (q : Verbal) :=
  Input q.site .s ∧ Linked q ∧ BeforeSita q ∧ Basic q ∧ Result q.site .«ṣ»

private def abhi (x : Component) : Verbal :=
  {prep := .abhi,edge := [lit .a,lit .bh,lit .i],item := x}

private def pari (x : Component) : Verbal :=
  {prep := .pari,edge := [lit .p,lit .a,lit .r,lit .i],item := x}

-- coverage: 8.3.63 | exactAugment | Realize the direct and aṭ-mediated paths to the main s for the applicable entries through sev, stopping before sita.
-- reading: 8.3.63 | exactAugment | Kāśikā inclusive api, at the first heading before the extension to copies. | Actual preverb, owner, ending and path, identified component and sense, nonfinal focus and result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactAugment : RuleExact "8.3.63" reachA ReachASpec := by
  refine ⟨?_,⟨{pari .sev with gap := [.augmentA]},by decide⟩,
    ⟨{pari .sita with gap := [.augmentA]},by decide⟩⟩
  intro q
  simp [reachA,ReachASpec,change_iff,linked_iff,before_iff,basic_iff,and_assoc]

def reachCopy (q : Verbal) :=
  let context := linked q && beforeSita q && repeated q
  if earlier.contains q.item then block q.site (context && q.atCopy)
  else change q.site context

def ReachCopySpec (q : Verbal) :=
  Input q.site .s ∧ Linked q ∧ BeforeSita q ∧ Repeated q ∧
    ((¬Earlier q.item ∧ Result q.site .«ṣ») ∨
     (Earlier q.item ∧ q.atCopy = true ∧ Result q.site .s))

theorem earlier_iff (x : Component) : earlier.contains x = true ↔ Earlier x := by
  simp [earlier,Earlier,List.contains_iff_mem]

private def copied (x : Component) : Verbal := {abhi x with atCopy := true}

-- coverage: 8.3.64 | exactCopy | From sthā through sev change the lexical s across its copy or the s of the copy itself, retaining the earlier five copy initials.
-- reading: 8.3.64 | exactCopy | Kāśikā reads abhyāsasya as niyama. A copied consonant other than s is never a target. | Owner-linked prefix and component, augment and copy path, sense, locus within copy or principal part and output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactCopy : RuleExact "8.3.64" reachCopy ReachCopySpec := by
  refine ⟨?_,⟨copied .senaya,by decide⟩,⟨copied .sunoti,by decide⟩⟩
  intro q
  have em : q.item ∈ earlier ↔ Earlier q.item := by simpa using earlier_iff q.item
  simp only [reachCopy,earlier_iff]
  by_cases h : Earlier q.item <;>
    simp [ReachCopySpec,em,h,change_iff,block_iff,
      linked_iff,before_iff,repeated_iff,and_assoc]

example : reachCopy {copied .sunoti with site := dental} ∧
    reachCopy {abhi .stha with gap := [.copy]} ∧
    ¬reachCopy {abhi .sunoti with gap := [.copy]} := by decide

def eleven (q : Verbal) :=
  change q.site (linked q && initialGroup q &&
    (basic q || later.contains q.item && repeated q))

def ElevenSpec (q : Verbal) :=
  Input q.site .s ∧ Linked q ∧ InitialGroup q ∧
   (Basic q ∨ (Later q.item ∧ Repeated q)) ∧ Result q.site .«ṣ»

-- coverage: 8.3.65 | exactEleven | Under a governing preverb change s of the eleven listed components, applying both gap headings with their different extents.
-- reading: 8.3.65 | exactEleven | Kāśikā on the specific action governed, including senaya and śap sedh, before optional 71 for stu and svañj. | Prefix end and syntactic ownership, lexical component including formation, intervening pieces, position and edit. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactEleven : RuleExact "8.3.65" eleven ElevenSpec := by
  refine ⟨?_,⟨{abhi .sunoti with gap := [.augmentA]},by decide⟩,
    ⟨{abhi .sunoti with owner := 1},by decide⟩⟩
  intro q
  simp [eleven,ElevenSpec,change_iff,linked_iff,initial_iff,basic_iff,
    repeated_iff,later,Later,List.contains_iff_mem,and_assoc]

example : eleven (abhi .sedh) ∧ ¬eleven (abhi .sidhDiv) ∧
    ¬eleven {abhi .sic with upasarga := false} ∧
    ¬eleven {abhi .sic with gap := [.intervening]} := by decide

def expanded (test : Verbal → Bool) (q : Verbal) :=
  change q.site (linked q && test q && full q)

def Expanded (law : Verbal → Prop) (q : Verbal) :=
  Input q.site .s ∧ Linked q ∧ law q ∧ Full q ∧ Result q.site .«ṣ»

theorem expanded_iff {test : Verbal → Bool} {law : Verbal → Prop}
    (h : ∀ q, test q = true ↔ law q) (q : Verbal) :
    expanded test q = true ↔ Expanded law q := by
  simp [expanded,Expanded,change_iff,linked_iff,h,full_iff,and_assoc]

private def prati (x : Component) : Verbal :=
  {prep := .prati,edge := [lit .p,lit .r,lit .a,lit .t,lit .i],item := x}

private def ava (x : Component) (s : Sense) : Verbal :=
  {prep := .ava,edge := [lit .a,lit .v,lit .a],item := x,sense := s}

-- coverage: 8.3.66 | exactSit | Apply ṣatva to sad from the same preverbal source, excluding prati and extending over aṭ or reduplication.
-- reading: 8.3.66 | exactSit | Kāśikā retains both headings and excludes pratisīdati. | Preverb identity, phonological edge, owner, sad, grammatical path, local site and output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactSit : RuleExact "8.3.66" (expanded sit) (Expanded SitSpec) := by
  exact ⟨expanded_iff sit_iff,⟨{pari .sad with gap := [.copy]},by decide⟩,
    ⟨prati .sad,by decide⟩⟩

-- coverage: 8.3.67 | exactProp | Change the s of stanbh from the prefix trigger even with prati, including inherited augment and copy paths.
-- reading: 8.3.67 | exactProp | Kāśikā drops aprateḥ. Bālamanoramā takes the inherent nasal entry. | Preverb identity and sounds, its syntactic attachment, root provenance, path and proposed form. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactProp : RuleExact "8.3.67" (expanded propUp) (Expanded PropUpSpec) := by
  exact ⟨expanded_iff propUp_iff,⟨prati .stanbh,by decide⟩,⟨prati .stabhNum,by decide⟩⟩

-- coverage: 8.3.68 | exactSupport | Extend stanbh to ava specifically for support or nearness, despite the lack of the usual conditioning sound.
-- reading: 8.3.68 | exactSupport | Kāśikā takes āvidūrya as lack of distance, distinct from immobilization by cold. | Grammatical ava, dependency, lexical stanbh, meaning, path, position and result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactSupport : RuleExact "8.3.68" (expanded leanOn) (Expanded LeanOnSpec) := by
  exact ⟨expanded_iff leanOn_iff,⟨ava .stanbh .support,by decide⟩,
    ⟨ava .stanbh .other,by decide⟩⟩

-- coverage: 8.3.69 | exactEat | With vi or ava retroflex the s of svan in the sense of noisy eating, including augment and copy cases.
-- reading: 8.3.69 | exactEat | Kāśikā takes ca to carry ava and excludes ordinary sounding such as a drum. | Governing prefix, host identity and eating sense, interveners, selected s and output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactEat : RuleExact "8.3.69" (expanded eat) (Expanded EatSpec) := by
  exact ⟨expanded_iff eat_iff,⟨{ava .svan .eatNoisily with gap := [.copy]},by decide⟩,
    ⟨ava .svan .other,by decide⟩⟩

example : ¬expanded propUp (ava .stanbh .near) ∧
    expanded leanOn (ava .stanbh .near) := by decide


def immediate (q : Verbal) := !q.atCopy && q.gap.isEmpty

def onThree (q : Verbal) := change q.site (linked q && three q &&
   ((q.item == .sev && full q) ||
    (([Component.sita,.saya] ++ lastFive).contains q.item && immediate q)))

def OnThreeSpec (q : Verbal) :=
  Input q.site .s ∧ Linked q ∧ Three q ∧
    ((q.item = .sev ∧ Full q) ∨
      (((q.item = .sita ∨ q.item = .saya) ∨ LastFive q.item) ∧
        q.atCopy = false ∧ q.gap = [])) ∧ Result q.site .«ṣ»

-- coverage: 8.3.70 | exactThree | For pari, ni or vi change the s of sev with both extensions and the remaining seven in direct contact.
-- reading: 8.3.70 | exactThree | Kāśikā and Bālamanoramā on the components including both derivatives of ṣiñ, before the aṭ option. | Prefix attachment, analysed item including suṭ, position, intervening pieces and output. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.70.htm
theorem exactThree : RuleExact "8.3.70" onThree OnThreeSpec := by
  refine ⟨?_,⟨pari .sut,by decide⟩,⟨{pari .saya with gap := [.augmentA]},by decide⟩⟩
  intro q
  simp [onThree,OnThreeSpec,immediate,change_iff,linked_iff,three_iff,
    full_iff,lastFive,LastFive,List.contains_iff_mem,and_assoc,or_assoc]

def optionalA (q : Verbal) :=
  allow q.site (linked q && three q && lastFive.contains q.item &&
    !q.atCopy && q.gap == [Gap.augmentA])

def OptionalASpec (q : Verbal) :=
  Input q.site .s ∧ Linked q ∧ Three q ∧ LastFive q.item ∧
  q.atCopy = false ∧ q.gap = [.augmentA] ∧ Both q.site

private def augmented (x : Component) : Verbal := {pari x with gap := [.augmentA]}

-- coverage: 8.3.71 | exactFive | With aṭ intervening, give both s and ṣ to siv, sah, suṭ, stu and svañj after pari, ni or vi.
-- reading: 8.3.71 | exactFive | Nyāsa reads the last two as already receiving ṣ from 65 with 63 and the other three as newly covered. | Syntactic attachment, preverb, specific item and path, target position and proposed alternative. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.71.htm
theorem exactFive : RuleExact "8.3.71" optionalA OptionalASpec := by
  refine ⟨?_,⟨{augmented .stu with site := dental},by decide⟩,⟨pari .stu,by decide⟩⟩
  intro q
  simp [optionalA,OptionalASpec,allow_iff,linked_iff,three_iff,lastFive,
    LastFive,List.contains_iff_mem,and_assoc]

theorem paths_disjoint (q : Verbal) (h : optionalA q) : onThree q = false := by
  have hs := (exactFive.iff_spec q).mp h
  have drop : q.item ≠ .sev := by
    rcases hs.2.2.2.1 with b|b|b|b|b <;> simp [b]
  have e : (q.item == Component.sev) = false := by simp [drop]
  simp [onThree,e,immediate,hs.2.2.2.2.2.1,change,Retroflexion.test]

example : eleven (augmented .stu) ∧ optionalA (augmented .stu) ∧
    optionalA {augmented .stu with site := dental} ∧
    ¬eleven (augmented .sut) ∧ optionalA (augmented .sut) ∧
    optionalA {augmented .sut with site := dental} := by decide



/-! ## Vedic usage

52 follows the reading of pātu as the singular imperative of
protective pā (the Nyāsa analyses tip of loṭ). We distinguish the
**variable proposal** from the choice fixed by a particular recitation.
Vasu's "diversely" means that both outcomes occur within this domain.
The computation records the two local possibilities, without granting
a choice to vary the text of an individual mantra. The Kāśikā illustrates
the changed outcome with divas and rājñas and the unchanged one with
pariṣadaḥ.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.52.htm
-/

open SibilantLimits (Recital variantS variantS_iff VedicContact EitherS
  Sequence connectedVedic ConnectedVedic connectedVedic_iff vedic Vedic vedic_iff)

def protect (q : Recital) := variantS q
  (q.origin == .ablative && q.root == "pā-rakṣaṇe" &&
    q.following == "pātu" && q.c.y == Sibilants.lit .p)

def ProtectSpec (q : Recital) :=
  VedicContact q ∧ q.origin = .ablative ∧ q.root = "pā-rakṣaṇe" ∧
  q.following = "pātu" ∧ q.c.y = Sibilants.lit .p ∧ EitherS q

private def divas : Recital :=
  {c := Sibilants.propose .visarga (Sibilants.lit .p) (Sibilants.lit .s),
   first := "div",origin := .ablative,root := "pā-rakṣaṇe",following := "pātu"}

-- coverage: 8.3.52 | exactProtect | Identify the Vedic ablative visarga domain before protective pātu and the two outcomes of the variable prescription.
-- reading: 8.3.52 | exactProtect | Vasu on pātu, with the Nyāsa's loṭ analysis. Bahulam describes variation across usage, without predicting individual recitations. | Register, immediately following form and root identity, case provenance, sound contact and local proposal. | https://sanskritvidya.com/panini/8/3/52
theorem exactProtect : RuleExact "8.3.52" protect ProtectSpec := by
  refine ⟨?_,⟨divas,by decide⟩,⟨{divas with origin := .genitive},by decide⟩⟩
  intro q
  simp [protect,ProtectSpec,variantS_iff,and_assoc]

example : protect {divas with first := "pariṣad", c := Sibilants.propose .visarga (Sibilants.lit .p) .visarga} := by decide

/-- The ending is that of the root at this point, before the following
affix, so that e.g. the n of san before in is still visible. For 108
use the Kāśikā's first niyama analysis on the preceding-word proposal.
The alternative discussion about the desiderative is not assumed. -/
structure Gain where
  seq : Sequence
  root : String
  rootRemainder : List Letter

def win (q : Gain) :=
  let ctx := connectedVedic q.seq && q.seq.indexInUnit == 0 && q.root == "san"
  if q.rootRemainder.getLast? == some (lit .n) then block q.seq.site ctx
  else change q.seq.site ctx

def EndingN (q : Gain) := ∃ xs, q.rootRemainder = xs ++ [lit .n]

def WinSpec (q : Gain) :=
  Input q.seq.site .s ∧ ConnectedVedic q.seq ∧ q.seq.indexInUnit = 0 ∧
  q.root = "san" ∧ ((EndingN q ∧ Result q.seq.site .s) ∨
    (¬EndingN q ∧ Result q.seq.site .«ṣ»))

private def gosa : Gain :=
  ⟨{site := after [lit .o],register := .rc},"san",[.simple .aa]⟩

-- coverage: 8.3.108 | exactGain | Enforce the Vedic preceding-word restriction for san, changing the s when n is lost and retaining it in the n-final root.
-- reading: 8.3.108 | exactGain | Kāśikā on sanoter anaḥ, first interpretation of niyama with gosanim as counterexample, before other vetoes. | Preceding pada boundary and sounds, register, identified san with entire current root remainder and output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactGain : RuleExact "8.3.108" win WinSpec := by
  refine ⟨?_,⟨gosa,by decide⟩,
    ⟨{gosa with rootRemainder := [lit .a,lit .n]},by decide⟩⟩
  intro q
  have en : q.rootRemainder.getLast? = some (lit .n) ↔ EndingN q :=
    List.getLast?_eq_some_iff
  by_cases h : EndingN q <;>
    simp [win,WinSpec,en,h,change_iff,block_iff,connectedVedic_iff,and_assoc]

example : win {gosa with seq := {gosa.seq with site := after [lit .o] .s}, rootRemainder := [lit .a,lit .n]} := by decide

/-- 109 takes the preceding word by identity, dispensing with the iṇ
condition for the two named words. In the undivided reading, ca also
takes in ṛti. This uses the lexical form before independent lengthening.
See the Nyāsa on *saheḥ pṛtanartābhyāṃ ca* printed under 111 at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.111.htm . -/
structure Overcome where
  seq : Sequence
  previous : String
  root : String

def overcome (q : Overcome) :=
  change q.seq.site (vedic q.seq.register && q.seq.indexInUnit == 0 &&
    q.root == "sah" && ["pṛtanā","ṛta","ṛti"].contains q.previous)

def OvercomeSpec (q : Overcome) :=
  Input q.seq.site .s ∧ Vedic q.seq.register ∧ q.seq.indexInUnit = 0 ∧
  q.root = "sah" ∧ (q.previous = "pṛtanā" ∨ q.previous = "ṛta" ∨
   q.previous = "ṛti") ∧ Result q.seq.site .«ṣ»

private def rti : Overcome :=
  ⟨{site := after [.simple .ii],register := .rc},"ṛti","sah"⟩

-- coverage: 8.3.109 | exactOvercome | Change Vedic sah after pṛtanā and ṛta, including ṛti by ca and excluding a break in saṃhitā.
-- reading: 8.3.109 | exactOvercome | Kāśikā and Nyāsa reading without yogavibhāga. This specific grant does not require sāḍ or a general iṇ trigger. | Immediately preceding lexical entry, following root, boundary, register, contact and proposed output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactOvercome : RuleExact "8.3.109" overcome OvercomeSpec := by
  refine ⟨?_,⟨rti,by decide⟩,⟨{rti with seq :=
    {rti.seq with site := {sharp with inSamhita := false}}},by decide⟩⟩
  intro q
  simp [overcome,OvercomeSpec,change_iff,vedic_iff,List.contains_iff_mem,and_assoc]



/-! ## The separate lexical prescription of 98

Take the numbered gaṇapāṭha in the edition linked below, including
su with sedha in item 4. Use the readings suṣṭhu, duṣṭhu, nauṣecana
and dundubhiṣevaṇa in the Kāśikā for the disputed items. The
remaining two generalizations in the gaṇa are the independently
numbered 99 and 100 in the pinned text, treated in SibilantLimits.
Here we take the enumerated lexical reading, without extrapolating
unknown entries from the Kāśikā's concluding general observation.

The two keys are **lexical constituents**, identified prior to the
current edit. Nis and dus include their phonological variants. Gauri
uses the shortened i, snika the derivative of snā with k, sāham the
prescribed form with jala, and sthu the particular uṇādi derivative.
The last pair of compounds are the genitive formations described
in the Nyāsa. This changes only the locus s. Neither subsequent
assimilation of adjacent stops nor ṇatva is applied here.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.98.htm
-/

inductive First where
  | su | nis | dus | gauri | prati | jala | nau | dundubhi | other
  deriving DecidableEq

inductive Second where
  | sama | sedha | sandhi | sthu | saktha | snika | saham | secana | sevana | other
  deriving DecidableEq

structure Pair where
  first : First
  second : Second
  inName : Bool := false
  index : Nat := 0
  site : Site := sharp

def lexical (q : Pair) :=
  let common := [Second.sama,.sedha,.sandhi].contains q.second
  let special := [(First.prati,Second.snika),(.jala,.saham),(.nau,.secana),
    (.dundubhi,.sevana)].contains (q.first,q.second)
  (common && [First.su,.nis,.dus].contains q.first) ||
    (q.second == .sthu && [First.su,.dus].contains q.first) ||
    (q.second == .saktha && q.first == .gauri && q.inName) || special

inductive Listed : First → Second → Bool → Prop where
  | common {x y n} : (x = .su ∨ x = .nis ∨ x = .dus) →
    (y = .sama ∨ y = .sedha ∨ y = .sandhi) → Listed x y n
  | well {n} : Listed .su .sthu n
  | badly {n} : Listed .dus .sthu n
  | name : Listed .gauri .saktha true
  | bath {n} : Listed .prati .snika n
  | water {n} : Listed .jala .saham n
  | boat {n} : Listed .nau .secana n
  | drum {n} : Listed .dundubhi .sevana n

theorem lexical_iff (q : Pair) :
    lexical q = true ↔ Listed q.first q.second q.inName := by
  rcases q with ⟨x,y,n,_,_⟩
  simp only [lexical,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem,
    List.mem_cons,List.not_mem_nil,or_false,beq_iff_eq,Prod.mk.injEq]
  constructor
  · rintro (((⟨h,k⟩|⟨rfl,h⟩)|⟨⟨rfl,rfl⟩,rfl⟩)|h)
    · exact .common k h
    · rcases h with rfl|rfl
      · exact .well
      · exact .badly
    · exact .name
    · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact .bath
      · exact .water
      · exact .boat
      · exact .drum
  · intro h
    cases h with
    | common f b => exact .inl (.inl (.inl ⟨b,f⟩))
    | _ => simp

def listedPair (q : Pair) := change q.site (q.index == 0 && lexical q)

def ListedPairSpec (q : Pair) :=
  Input q.site .s ∧ q.index = 0 ∧ Listed q.first q.second q.inName ∧ Result q.site .«ṣ»

-- coverage: 8.3.98 | exactPairs | Change initial s of the second component for the sixteen suṣāmādi entries, restricting gauri with saktha to naming.
-- reading: 8.3.98 | exactPairs | Numbered gaṇapāṭha items 1 through 16 with Kāśikā variants for 10, 11, 15 and 16. The two gaṇasūtras are separate 99 and 100. | Components identified by lexical analysis before ṣatva, naming, focus within second component, contact and result. | https://ashtadhyayi.com/sutraani/8/3/98
theorem exactPairs : RuleExact "8.3.98" listedPair ListedPairSpec := by
  refine ⟨?_,⟨{first := .gauri,second := .saktha,inName := true},by decide⟩,
    ⟨{first := .gauri,second := .saktha},by decide⟩⟩
  intro q
  simp [listedPair,ListedPairSpec,change_iff,lexical_iff,and_assoc]

end Panini.Certified.SibilantCases
