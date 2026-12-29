import Panini.RuleExact
import Panini.Batch.B126

/-!
# Local ṣatva, ḍhatva and their prohibitions in 8.3

The numbering is that of the pinned text. From 8.3.101 on, the Kāśikā
edition linked below is two numbers lower. We match wording, not the
number printed there. The witnesses and readings are based on that
commentary, with variants identified below.

A query proposes a *local* output, before any subsequent ṣṭutva,
ṇatva etc. The executable relation edits the focused phoneme in an
arbitrary stretch of text and checks the whole returned stretch.
The flanking lists are the size of the chosen window, not necessarily
whole words. Lexical identity, derivational provenance, word boundaries
and syntactic dependencies are supplied by a parse, not inferred from a
window. A stem or prefix name always designates the grammatical item,
including its regular surface variants. E.g. nis also covers the prefix
as spelled nir or niḥ, independently of the target s.

A conditional permission grants no output off its domain. Within its
domain it may prescribe retroflexion, license both, or positively veto a
proposed retroflexion. Vetoes apply to the proposal described, not to
other possible sources of ṣ. Neither global priorities nor a derivation
from unanalysed spelling are claimed.
-/

namespace Panini.Certified.Retroflexion

open Batch.B126 (Phone)

inductive Letter where
  | simple (p : Phone)
  | pluta (radical : Sound)
  | num | visarga | other
  deriving DecidableEq

def lit (x : Sound) := Letter.simple (.p x)

def base : Letter → Option Sound
  | .simple p => some p.radical
  | .pluta x => some x
  | _ => none

structure Site where
  focus : Letter := lit .s
  before : List Letter := []
  after : List Letter := []
  inSamhita : Bool := true
  padaFinal : Bool := false
  out : List Letter

inductive Policy where | must | may | veto

def options (fromSound toSound : Sound) : Policy → List Sound
  | .must => [toSound]
  | .may => [toSound,fromSound]
  | .veto => [fromSound]

def test (c : Site) (b : Bool) (fromSound toSound : Sound) (p : Policy) :=
  c.inSamhita && !c.padaFinal && c.focus == lit fromSound && b &&
    (options fromSound toSound p).any (fun sym =>
       c.before ++ (lit sym :: c.after) == c.out)

def Input (c : Site) (x : Sound) :=
  c.inSamhita = true ∧ c.padaFinal = false ∧ c.focus = lit x

def Result (c : Site) (sym : Sound) := c.before ++ (lit sym :: c.after) = c.out
def change (c : Site) (b : Bool) := test c b .s .«ṣ» .must
def allow (c : Site) (b : Bool) := test c b .s .«ṣ» .may
def block (c : Site) (b : Bool) := test c b .s .«ṣ» .veto
def Both (c : Site) := Result c .«ṣ» ∨ Result c .s

theorem change_iff (c : Site) (b : Bool) :
    change c b = true ↔ Input c .s ∧ b = true ∧ Result c .«ṣ» := by
  simp [change,test,Input,Result,options,and_assoc]

theorem allow_iff (c : Site) (b : Bool) :
    allow c b = true ↔ Input c .s ∧ b = true ∧ Both c := by
  simp [allow,test,Input,Result,Both,options,and_assoc]

theorem block_iff (c : Site) (b : Bool) :
    block c b = true ↔ Input c .s ∧ b = true ∧ Result c .s := by
  simp [block,test,Input,Result,options,and_assoc]

def sharp : Site := {out := [lit .«ṣ»]}
def dental : Site := {out := [lit .s]}

/-- Governing relation and adjacency are separate. The prefix can
belong to the same verb but be separated from this root, for example
by aṭ, an abhyāsa or another preverb. -/
inductive Preverb where
  | anu | vi | pari | abhi | ni | nis | prati | ava | other
  deriving DecidableEq

inductive Gap where | augmentA | copy | intervening
  deriving DecidableEq

inductive Verb where
  | syand | skand | sphur | sphul | skabh | stan | «as» | sna
  | svid | svad | sah | sic | sedh | stambh | siv | sunoti | other
  deriving DecidableEq

inductive Suffix where | kta | ktavatu | ac | yang | cang | sya | san | other
  deriving DecidableEq

inductive Life where | animate | inanimate
  deriving DecidableEq

structure Prefixed where
  site : Site := sharp
  prep : Preverb
  governor : Nat := 0
  stem : Nat := 0
  isUpasarga : Bool := true
  between : List Gap := []
  root : Verb
  indexInRoot : Nat := 0
  suffix : Suffix := .other
  subjects : List Life := []
  eastern : Bool := false
  bharata : Bool := false

def nextTo (q : Prefixed) :=
  q.isUpasarga && q.governor == q.stem && q.between.isEmpty && q.indexInRoot == 0

def Linked (q : Prefixed) :=
  q.isUpasarga = true ∧ q.governor = q.stem ∧ q.between = [] ∧ q.indexInRoot = 0

theorem nextTo_iff (q : Prefixed) : nextTo q = true ↔ Linked q := by
  simp [nextTo,Linked,and_assoc]

def flow (q : Prefixed) := allow q.site (nextTo q &&
  [Preverb.anu,.vi,.pari,.abhi,.ni].contains q.prep &&
  q.root == .syand && q.subjects.any (· == .inanimate))

def FlowSpec (q : Prefixed) :=
  Input q.site .s ∧ Linked q ∧
  (q.prep = .anu ∨ q.prep = .vi ∨ q.prep = .pari ∨ q.prep = .abhi ∨ q.prep = .ni) ∧
  q.root = .syand ∧ Life.inanimate ∈ q.subjects ∧ Both q.site

private def fishAndWater : Prefixed :=
  {prep := .anu, root := .syand, subjects := [.animate,.inanimate]}

-- coverage: 8.3.72 | exactFlow | Both initial s and ṣ of syand after the five prefixes when there is an inanimate subject, including a mixed pair.
-- reading: 8.3.72 | exactFlow | Kāśikā reads aprāṇi as allowing the fish-and-water dual, without carrying forward aṭ. | Analysed prefix and governor, interveners, root locus and individual animate or inanimate subjects. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactFlow : RuleExact "8.3.72" flow FlowSpec := by
  refine ⟨?_,⟨fishAndWater,by decide⟩,⟨{fishAndWater with subjects := [.animate]},by decide⟩⟩
  intro q
  simp [flow,FlowSpec,allow_iff,nextTo_iff,List.any_eq_true,and_assoc]


def leapVi (q : Prefixed) :=
  allow q.site (nextTo q && q.prep == .vi && q.root == .skand &&
    ![Suffix.kta,.ktavatu].contains q.suffix)

def LeapViSpec (q : Prefixed) :=
  Input q.site .s ∧ Linked q ∧ q.prep = .vi ∧ q.root = .skand ∧
  q.suffix ≠ .kta ∧ q.suffix ≠ .ktavatu ∧ Both q.site

-- coverage: 8.3.73 | exactLeapVi | Optional change on vi plus skand, outside the two niṣṭhā suffixes.
-- reading: 8.3.73 | exactLeapVi | Kāśikā excludes e.g. viskanna from this grant. | Upasarga dependency and position, root provenance, suffix identity including kta and ktavatu. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactLeapVi : RuleExact "8.3.73" leapVi LeapViSpec := by
  refine ⟨?_,⟨{prep := .vi,root := .skand},by decide⟩,
    ⟨{prep := .vi,root := .skand,suffix := .kta},by decide⟩⟩
  intro q
  simp [leapVi,LeapViSpec,allow_iff,nextTo_iff,and_assoc]

def leapPari (q : Prefixed) :=
  allow q.site (nextTo q && q.prep == .pari && q.root == .skand)

def LeapPariSpec (q : Prefixed) :=
  Input q.site .s ∧ Linked q ∧ q.prep = .pari ∧ q.root = .skand ∧ Both q.site

private def pariskanna : Prefixed := {prep := .pari,root := .skand,suffix := .kta}

-- coverage: 8.3.74 | exactLeapPari | Allow both treatments of skand after pari, including niṣṭhā, before the separate fixed form of 75.
-- reading: 8.3.74 | exactLeapPari | Kāśikā treats the separate rule as cutting off aniṣṭhāyām. | Upasarga dependency and adjacency, root locus. This is the general proposal before the regional veto. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactLeapPari : RuleExact "8.3.74" leapPari LeapPariSpec := by
  refine ⟨?_,⟨pariskanna,by decide⟩,⟨{pariskanna with governor := 2},by decide⟩⟩
  intro q
  simp [leapPari,LeapPariSpec,allow_iff,nextTo_iff,and_assoc]

def easternUsage (q : Prefixed) :=
  block q.site (nextTo q && q.prep == .pari && q.root == .skand &&
    q.suffix == .ac && q.eastern && q.bharata)

def EasternUsageSpec (q : Prefixed) :=
  Input q.site .s ∧ Linked q ∧ q.prep = .pari ∧ q.root = .skand ∧
  q.suffix = .ac ∧ q.eastern = true ∧ q.bharata = true ∧ Result q.site .s

private def pariskanda : Prefixed :=
  {pariskanna with site := dental,suffix := .ac,eastern := true,bharata := true}

-- coverage: 8.3.75 | exactEasternUsage | Veto ṣ of pariskanda in the Eastern Bharata domain, retaining s.
-- reading: 8.3.75 | exactEasternUsage | Kāśikā first analysis with ac, treating Bharata as a restriction on eastern usage. Alternative niṣṭhā analysis omitted. | Lexical components, ac derivation, usage region and group, as a restriction on 74. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactEasternUsage : RuleExact "8.3.75" easternUsage EasternUsageSpec := by
  refine ⟨?_,⟨pariskanda,by decide⟩,⟨{pariskanda with bharata := false},by decide⟩⟩
  intro q
  simp [easternUsage,EasternUsageSpec,block_iff,nextTo_iff,and_assoc]

theorem regionalContrast :
    leapPari {pariskanda with site := sharp} = true ∧
    easternUsage {pariskanda with site := sharp} = false ∧
    easternUsage pariskanda = true ∧
    easternUsage {pariskanda with suffix := .kta} = false := by decide

def flicker (q : Prefixed) :=
  allow q.site (nextTo q && [Preverb.nis,.ni,.vi].contains q.prep &&
    [Verb.sphur,.sphul].contains q.root)

def FlickerSpec (q : Prefixed) :=
  Input q.site .s ∧ Linked q ∧ (q.prep = .nis ∨ q.prep = .ni ∨ q.prep = .vi) ∧
  (q.root = .sphur ∨ q.root = .sphul) ∧ Both q.site

-- coverage: 8.3.76 | exactFlicker | Allow dental or retroflex for both sphur and sphul following nis, ni or vi.
-- reading: 8.3.76 | exactFlicker | Kāśikā carries the option and reads the first prefix as nis. | Prefix lexeme including its allomorphs, same verb, adjacent root and initial locus. Other sibilants unchanged here. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactFlicker : RuleExact "8.3.76" flicker FlickerSpec := by
  refine ⟨?_,⟨{prep := .nis,root := .sphul,site := dental},by decide⟩,
    ⟨{prep := .pari,root := .sphul},by decide⟩⟩
  intro q
  simp [flicker,FlickerSpec,allow_iff,nextTo_iff,and_assoc]

def propUp (q : Prefixed) :=
  change q.site (nextTo q && q.prep == .vi && q.root == .skabh)

def PropUpSpec (q : Prefixed) :=
  Input q.site .s ∧ Linked q ∧ q.prep = .vi ∧ q.root = .skabh ∧ Result q.site .«ṣ»

-- coverage: 8.3.77 | exactPropUp | Require the retroflex of skabhnāti after vi, rejecting unchanged s.
-- reading: 8.3.77 | exactPropUp | Kāśikā takes nityam as terminating the option. | Upasarga dependency and position, root including derivatives traced to skabhnāti. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactPropUp : RuleExact "8.3.77" propUp PropUpSpec := by
  refine ⟨?_,⟨{prep := .vi,root := .skabh},by decide⟩,
    ⟨{prep := .vi,root := .skabh,site := dental},by decide⟩⟩
  intro q
  simp [propUp,PropUpSpec,change_iff,nextTo_iff,and_assoc]


/-! ## dh of endings
The contact point is the start of the *formation* containing dh,
not necessarily the sound immediately before dh (which could be ī).
Thus the pre-contact sounds in this parse need not have the same
extent as the carrier window. `it` identifies the iṭ just before the
formation, not a base that happens to end in i. In the iṭ case the list
ends immediately *before* iṭ. We take the latter view in Kāśikā 79:
the preceding iṇ need not be the end of the aṅga, so yuṭ's y counts.
-/
inductive Formation where | shidhvam | lung | lit | other
  deriving DecidableEq

inductive Contact where | anga | it | other
  deriving DecidableEq

structure Endings where
  site : Site
  owner : Formation
  contact : Contact
  left : List Letter

def inEnd (xs : List Letter) :=
  (xs.getLast?.bind base).any (decode .i 6).contains

def InEnd (xs : List Letter) :=
  ∃ x, xs.getLast? = some x ∧
    ∃ z ∈ [Sound.i,.u,.«ṛ»,.«ḷ»,.e,.o,.ai,.au,.h,.y,.v,.r,.l], base x = some z

theorem inEnd_iff (xs : List Letter) : inEnd xs = true ↔ InEnd xs := by
  have h : decode .i 6 = [.i,.u,.«ṛ»,.«ḷ»,.e,.o,.ai,.au,.h,.y,.v,.r,.l] := by decide
  unfold inEnd InEnd
  cases xs.getLast? with
  | none => simp
  | some x => cases hx : base x <;> simp [h,hx]

def dentalEnding (q : Endings) :=
  inEnd q.left && [Formation.shidhvam,.lung,.lit].contains q.owner

def DentalEnding (q : Endings) :=
  InEnd q.left ∧ (q.owner = .shidhvam ∨ q.owner = .lung ∨ q.owner = .lit)

theorem ending_iff (q : Endings) : dentalEnding q = true ↔ DentalEnding q := by
  simp [dentalEnding,DentalEnding,inEnd_iff]

def retroDh (q : Endings) :=
  test q.site (q.contact == .anga && dentalEnding q) .dh .«ḍh» .must

def RetroDhSpec (q : Endings) :=
  Input q.site .dh ∧ q.contact = .anga ∧ DentalEnding q ∧ Result q.site .«ḍh»

private def cyoshi : Endings :=
  {site := {focus := lit .dh, before := [lit .«ṣ»,.simple .ii], after := [lit .v],
            out := [lit .«ṣ»,.simple .ii,lit .«ḍh»,lit .v]},
   owner := .shidhvam, contact := .anga, left := [lit .c,lit .y,lit .o]}

-- coverage: 8.3.78 | exactRetroDh | Change dh of ṣīdhvam, luṅ or liṭ to ḍh on direct contact of the formation with an iṇ-final aṅga.
-- reading: 8.3.78 | exactRetroDh | Kāśikā and Nyāsa attach the condition to the formation, excluding ku and a mere internal sequence. The iṭ branch is distinguished in 79. | Formation owning the locus, morphological contact and actual letters preceding the formation. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.78.htm
theorem exactRetroDh : RuleExact "8.3.78" retroDh RetroDhSpec := by
  refine ⟨?_,⟨cyoshi,by decide⟩,⟨{cyoshi with left := [lit .p,lit .a,lit .k]},by decide⟩⟩
  intro q
  simp [retroDh,RetroDhSpec,test,Input,Result,options,ending_iff,and_assoc]

def itDh (q : Endings) :=
  test q.site (q.contact == .it && dentalEnding q) .dh .«ḍh» .may

def ItDhSpec (q : Endings) :=
  Input q.site .dh ∧ q.contact = .it ∧ DentalEnding q ∧
    (Result q.site .«ḍh» ∨ Result q.site .dh)

private def lavishi : Endings :=
  {cyoshi with contact := .it,left := [lit .l,lit .a,lit .v]}

-- coverage: 8.3.79 | exactItDh | Both dh and ḍh in those formations with immediately preceding iṭ after iṇ.
-- reading: 8.3.79 | exactItDh | Kāśikā second reading with iṇ alone retained, including y of yuṭ. | Formation and iṭ analysis, letters immediately before iṭ, focused dh and proposed window. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.79.htm
theorem exactItDh : RuleExact "8.3.79" itDh ItDhSpec := by
  refine ⟨?_,⟨lavishi,by decide⟩,⟨{lavishi with left := [.simple .aa,lit .s]},by decide⟩⟩
  intro q
  simp [itDh,ItDhSpec,test,Input,Result,options,ending_iff,and_assoc]

theorem yutCounts :
    itDh {lavishi with left := [lit .y],owner := .lit, site := {focus := lit .dh, out := [lit .dh]}} = true ∧
    itDh {lavishi with left := [lit .y],owner := .lit, site := {focus := lit .dh, out := [lit .«ḍh»]}} = true := by decide


/-! ## Compound members
The pair identifies the two neighbouring grammatical items *at
composition*, before further external sandhi. A retained inflection
(aluk) is part of the first item's name here. Thus mātṛ and mātur are
distinct, but the regular sandhi outputs mātuḥ and mātus still come from
the item mātur. We follow the Kāśikā's explicit extension in 85.
The second name is the stem, independently of its eventual inflection.
For 82 the separate current final sound distinguishes agnī from agni.
-/

structure Pair where
  site : Site := sharp
  first : String
  second : String
  interveners : List String := []
  position : Nat := 0
  compound : Bool := true
  lastOfFirst : Letter := .other

def adjacent (q : Pair) := q.interveners.isEmpty && q.position == 0
def Adjacent (q : Pair) := q.interveners = [] ∧ q.position = 0

def joined (q : Pair) := q.compound && adjacent q
def Joined (q : Pair) := q.compound = true ∧ Adjacent q

theorem adjacent_iff (q : Pair) : adjacent q = true ↔ Adjacent q := by
  simp [adjacent,Adjacent]

theorem joined_iff (q : Pair) : joined q = true ↔ Joined q := by
  simp [joined,Joined,adjacent_iff]

def finger (q : Pair) :=
  change q.site (joined q && q.first == "aṅguli" && q.second == "saṅga")

def FingerSpec (q : Pair) :=
  Input q.site .s ∧ Joined q ∧ q.first = "aṅguli" ∧ q.second = "saṅga" ∧
  Result q.site .«ṣ»

private def anguli : Pair := {first := "aṅguli",second := "saṅga"}

-- coverage: 8.3.80 | exactFinger | Change initial s of saṅga in compound with preceding aṅguli.
-- reading: 8.3.80 | exactFinger | Kāśikā requires a compound, excluding a free phrase. | Member identities, constituency, interveners and locus in the second member. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactFinger : RuleExact "8.3.80" finger FingerSpec := by
  refine ⟨?_,⟨anguli,by decide⟩,⟨{anguli with compound := false},by decide⟩⟩
  intro q
  simp [finger,FingerSpec,change_iff,joined_iff,and_assoc]

def fear (q : Pair) :=
  change q.site (joined q && q.first == "bhīru" && q.second == "sthāna")

def FearSpec (q : Pair) :=
  Input q.site .s ∧ Joined q ∧ q.first = "bhīru" ∧ q.second = "sthāna" ∧
  Result q.site .«ṣ»

private def bhiru : Pair := {first := "bhīru",second := "sthāna"}

-- coverage: 8.3.81 | exactFear | Require ṣ of sthāna following bhīru in compound.
-- reading: 8.3.81 | exactFear | Kāśikā retains samāse. Later change of th is separate. | Member identities, constituency, interveners and locus in sthāna. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactFear : RuleExact "8.3.81" fear FearSpec := by
  refine ⟨?_,⟨bhiru,by decide⟩,⟨{bhiru with second := "sthala"},by decide⟩⟩
  intro q
  simp [fear,FearSpec,change_iff,joined_iff,and_assoc]

def fire (q : Pair) := change q.site (joined q && q.first == "agni" &&
  (["stut","stoma"].contains q.second ||
    (q.second == "soma" && q.lastOfFirst == .simple .ii)))

def FireSpec (q : Pair) :=
  Input q.site .s ∧ Joined q ∧ q.first = "agni" ∧
  (q.second = "stut" ∨ q.second = "stoma" ∨
     (q.second = "soma" ∧ q.lastOfFirst = .simple .ii)) ∧ Result q.site .«ṣ»

private def agnisoma : Pair :=
  {first := "agni",second := "soma",lastOfFirst := .simple .ii}

-- coverage: 8.3.82 | exactFire | Require ṣ for stut or stoma after agni in compound and for soma only after lengthened agnī.
-- reading: 8.3.82 | exactFire | Kāśikā excludes short agni before soma, including two boys so named. | Compound member identity, actual first-member final for the length condition, locus and adjacency. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactFire : RuleExact "8.3.82" fire FireSpec := by
  refine ⟨?_,⟨agnisoma,by decide⟩,⟨{agnisoma with lastOfFirst := lit .i},by decide⟩⟩
  intro q
  simp [fire,FireSpec,change_iff,joined_iff,and_assoc,or_assoc]

def lightLife (q : Pair) :=
  change q.site (joined q && ["jyotis","āyus"].contains q.first && q.second == "stoma")

def LightLifeSpec (q : Pair) :=
  Input q.site .s ∧ Joined q ∧ (q.first = "jyotis" ∨ q.first = "āyus") ∧
  q.second = "stoma" ∧ Result q.site .«ṣ»

-- coverage: 8.3.83 | exactLightLife | Require ṣ at the beginning of stoma compounded after jyotis or āyus.
-- reading: 8.3.83 | exactLightLife | Kāśikā cites the s-final lexical forms. Neither stut nor soma carries over. | Compound constituency, lexical items and initial site independent of a change to the first member. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactLightLife : RuleExact "8.3.83" lightLife LightLifeSpec := by
  refine ⟨?_,⟨{first := "jyotis",second := "stoma"},by decide⟩,
    ⟨{first := "āyus",second := "stut"},by decide⟩⟩
  intro q
  simp [lightLife,LightLifeSpec,change_iff,joined_iff,and_assoc]

def aunt (q : Pair) :=
  change q.site (joined q && ["mātṛ","pitṛ"].contains q.first && q.second == "svasṛ")

def AuntSpec (q : Pair) :=
  Input q.site .s ∧ Joined q ∧ (q.first = "mātṛ" ∨ q.first = "pitṛ") ∧
  q.second = "svasṛ" ∧ Result q.site .«ṣ»

private def maternal : Pair := {first := "mātṛ",second := "svasṛ"}

-- coverage: 8.3.84 | exactAunt | Change the first s of svasṛ after mātṛ or pitṛ as bare compound members.
-- reading: 8.3.84 | exactAunt | Kāśikā examples mātṛṣvasā and pitṛṣvasā. The internal second s is outside this contact. | Bare or inflected member identity, compound analysis and position in svasṛ. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactAunt : RuleExact "8.3.84" aunt AuntSpec := by
  refine ⟨?_,⟨maternal,by decide⟩,⟨{maternal with position := 3},by decide⟩⟩
  intro q
  simp [aunt,AuntSpec,change_iff,joined_iff,and_assoc]

def genitiveAunt (q : Pair) :=
  allow q.site (joined q && ["mātur","pitur"].contains q.first && q.second == "svasṛ")

def GenitiveAuntSpec (q : Pair) :=
  Input q.site .s ∧ Joined q ∧ (q.first = "mātur" ∨ q.first = "pitur") ∧
  q.second = "svasṛ" ∧ Both q.site

private def retained : Pair := {maternal with first := "mātur",site := dental}

-- coverage: 8.3.85 | exactGenitiveAunt | Both s and ṣ of svasṛ when mātur or pitur precedes in compound.
-- reading: 8.3.85 | exactGenitiveAunt | Kāśikā includes regular visarga and s reflexes of the r-final item, excluding syntactically free genitives. | Member analysis retaining the inflection, its historical identity through sandhi and locus in svasṛ. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactGenitiveAunt : RuleExact "8.3.85" genitiveAunt GenitiveAuntSpec := by
  refine ⟨?_,⟨retained,by decide⟩,⟨{retained with compound := false},by decide⟩⟩
  intro q
  simp [genitiveAunt,GenitiveAuntSpec,allow_iff,joined_iff,and_assoc]

theorem auntContrast :
    aunt {maternal with site := dental} = false ∧ aunt retained = false ∧
    genitiveAunt retained = true ∧ genitiveAunt {retained with site := sharp} = true ∧
    genitiveAunt maternal = false := by decide


/-! ## After the samāsa condition expires

For 86 we distinguish the last prefix (nis) from the immediately
preceding one, and a name of a sound from ordinary predication of
sounding. The site belongs to stan, not to the prefix. -/

structure Name where
  parsed : Prefixed
  prior : Preverb
  priorGovernor : Nat := 0
  priorUpasarga : Bool := true
  priorGap : List Gap := []
  isName : Bool
  denotesSound : Bool

def soundName (q : Name) := allow q.parsed.site (
  q.priorUpasarga && q.prior == .abhi && q.priorGovernor == q.parsed.stem &&
  q.priorGap.isEmpty && nextTo q.parsed && q.parsed.prep == .nis &&
  q.parsed.root == .stan && q.isName && q.denotesSound)

def SoundNameSpec (q : Name) :=
  Input q.parsed.site .s ∧ q.priorUpasarga = true ∧ q.prior = .abhi ∧
  q.priorGovernor = q.parsed.stem ∧ q.priorGap = [] ∧ Linked q.parsed ∧
  q.parsed.prep = .nis ∧ q.parsed.root = .stan ∧ q.isName = true ∧
  q.denotesSound = true ∧ Both q.parsed.site

private def abhinistana : Name :=
  {parsed := {prep := .nis,root := .stan},prior := .abhi,isName := true,denotesSound := true}

-- coverage: 8.3.86 | exactSoundName | License s and ṣ of stan when abhi and nis precede in that order in a name for a sound.
-- reading: 8.3.86 | exactSoundName | Kāśikā retains the option and drops samāse. Ordinary sounding of a drum is excluded. | Parsed consecutive prefix chain, shared governor, root locus, naming use and referent type. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactSoundName : RuleExact "8.3.86" soundName SoundNameSpec := by
  refine ⟨?_,⟨abhinistana,by decide⟩,⟨{abhinistana with isName := false},by decide⟩⟩
  intro q
  simp [soundName,SoundNameSpec,allow_iff,nextTo_iff,and_assoc]

/-- For 87 the iṇ or ku trigger must belong to the actual preverb.
The text to its right inside the preverb may consist of *one*
of the interveners of 58. Num is separately tagged, not a general
anusvāra. We use a right-to-left view of the preverb. -/

def velars : List Sound := [.k,.kh,.g,.gh,.«ṅ»]

def cause (x : Letter) := (base x).any (decode .i 6 ++ velars).contains
def Cause (x : Letter) :=
  ∃ z ∈ [Sound.i,.u,.«ṛ»,.«ḷ»,.e,.o,.ai,.au,.h,.y,.v,.r,.l,.k,.kh,.g,.gh,.«ṅ»],
    base x = some z

theorem cause_iff (x : Letter) : cause x = true ↔ Cause x := by
  have h : decode .i 6 = [.i,.u,.«ṛ»,.«ḷ»,.e,.o,.ai,.au,.h,.y,.v,.r,.l] := by decide
  unfold cause Cause
  cases base x <;> simp [h,velars]

def intervenes (x : Letter) :=
  [Letter.num,.visarga,lit .«ś»,lit .«ṣ»,lit .s].contains x

def Intervenes (x : Letter) :=
  x = .num ∨ x = .visarga ∨ x = lit .«ś» ∨ x = lit .«ṣ» ∨ x = lit .s

def governs (rev : List Letter) :=
  rev.head?.any cause || (rev.head?.any intervenes && rev.tail.head?.any cause)

def Governs (rev : List Letter) :=
  (∃ x xs, rev = x :: xs ∧ Cause x) ∨
  (∃ x z xs, rev = x :: z :: xs ∧ Intervenes x ∧ Cause z)

theorem governs_iff (rev : List Letter) : governs rev = true ↔ Governs rev := by
  cases rev with
  | nil => simp [governs,Governs]
  | cons x xs => cases xs <;> simp [governs,Governs,cause_iff,intervenes,Intervenes,and_assoc]

def yAc (xs : List Letter) :=
  (xs.head?.bind base).any (Sound.y :: decode .a 4).contains

def YAc (xs : List Letter) :=
  ∃ x rest, xs = x :: rest ∧
    ∃ z ∈ [Sound.y,.a,.i,.u,.«ṛ»,.«ḷ»,.e,.o,.ai,.au], base x = some z

theorem yAc_iff (xs : List Letter) : yAc xs = true ↔ YAc xs := by
  have h : decode .a 4 = [.a,.i,.u,.«ṛ»,.«ḷ»,.e,.o,.ai,.au] := by decide
  cases xs with
  | nil => simp [yAc,YAc]
  | cons x rest => cases hx : base x <;> simp [yAc,YAc,h,hx]

/-- The right window starts immediately after the root s, through
at least the next sound if present. The root named as is asti 'be'. -/
structure Being where
  parsed : Prefixed
  preceding : List Letter
  pradus : Bool := false

def be (q : Being) := change q.parsed.site (
  q.parsed.root == .«as» && q.parsed.indexInRoot == 0 && q.parsed.between.isEmpty &&
  ((q.parsed.isUpasarga && q.parsed.governor == q.parsed.stem &&
    governs q.preceding.reverse) || q.pradus) && yAc q.parsed.site.after)

def BeSpec (q : Being) :=
  Input q.parsed.site .s ∧ q.parsed.root = .«as» ∧ q.parsed.indexInRoot = 0 ∧
  q.parsed.between = [] ∧ ((q.parsed.isUpasarga = true ∧
  q.parsed.governor = q.parsed.stem ∧ Governs q.preceding.reverse) ∨ q.pradus = true) ∧
  YAc q.parsed.site.after ∧ Result q.parsed.site .«ṣ»

private def abhiSyat : Being :=
  {parsed := {prep := .abhi,root := .«as», site := {after := [lit .y],out := [lit .«ṣ»,lit .y]}},
   preceding := [lit .a,lit .bh,lit .i]}

-- coverage: 8.3.87 | exactBe | Change s of asti before y or a vowel after a triggering preverb or prādus.
-- reading: 8.3.87 | exactBe | Kāśikā takes an upasarga-internal cause under 57 and 58 or prādus, with y or ac following the s. | Lexical identity, immediate governing relation, preverb sounds with num distinguished, right window through the next sound. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactBe : RuleExact "8.3.87" be BeSpec := by
  refine ⟨?_,⟨abhiSyat,by decide⟩,⟨{abhiSyat with parsed := {abhiSyat.parsed with prep := .other}, preceding := [lit .p,lit .r,lit .a]},by decide⟩⟩
  intro q
  simp [be,BeSpec,change_iff,governs_iff,yAc_iff,and_assoc]

theorem blockedDoubleGap :
    governs [lit .s,.num,lit .i] = false ∧ governs [.visarga,lit .u] = true ∧
    governs [lit .s,lit .i] = true ∧ yAc [lit .t] = false := by decide


/-- A derived expression, whether by prefixation or composition. In
88 we use the prefix identities nis, dus also for nir, dur. The value
vToU is an actual vocalization event in the target root, distinguished
from replacement in the reduplicating syllable alone. -/

inductive Vocalization where | vToU | other | absent
  deriving DecidableEq

structure Derivative where
  pair : Pair
  leftHost : Nat := 0
  rightHost : Nat := 0
  vocalization : Vocalization := .absent
  skill : Bool := false

def within (q : Derivative) := adjacent q.pair && q.leftHost == q.rightHost
def Within (q : Derivative) := Adjacent q.pair ∧ q.leftHost = q.rightHost

theorem within_iff (q : Derivative) : within q = true ↔ Within q := by
  simp [within,Within,adjacent_iff]

def sleep (q : Derivative) := change q.pair.site (within q &&
  ["su","vi","nis","dus"].contains q.pair.first &&
  ((q.pair.second == "svap" && q.vocalization == .vToU) ||
    ["sūti","sama"].contains q.pair.second))

def SleepSpec (q : Derivative) :=
  Input q.pair.site .s ∧ Within q ∧
  (q.pair.first = "su" ∨ q.pair.first = "vi" ∨
   q.pair.first = "nis" ∨ q.pair.first = "dus") ∧
  ((q.pair.second = "svap" ∧ q.vocalization = .vToU) ∨
    q.pair.second = "sūti" ∨ q.pair.second = "sama") ∧ Result q.pair.site .«ṣ»

private def visupta : Derivative :=
  {pair := {first := "vi",second := "svap",compound := false},vocalization := .vToU}

-- coverage: 8.3.88 | exactSleep | Change s of samprasārita svap, literal sūti or sama following su, vi, nir or dur.
-- reading: 8.3.88 | exactSleep | Kāśikā reads supi as svap with actual samprasāraṇa in the root. A copy syllable alone does not qualify. | Lexical item identities, adjacency within a formation and provenance of vocalization. Before any subsequent copying. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.88.htm
theorem exactSleep : RuleExact "8.3.88" sleep SleepSpec := by
  refine ⟨?_,⟨visupta,by decide⟩,⟨{visupta with vocalization := .absent},by decide⟩⟩
  intro q
  simp [sleep,SleepSpec,change_iff,within_iff,and_assoc]

def bathe (q : Derivative) := change q.pair.site (within q &&
  ["ni","nadī"].contains q.pair.first && q.pair.second == "snā" && q.skill)

def BatheSpec (q : Derivative) :=
  Input q.pair.site .s ∧ Within q ∧ (q.pair.first = "ni" ∨ q.pair.first = "nadī") ∧
  q.pair.second = "snā" ∧ q.skill = true ∧ Result q.pair.site .«ṣ»

private def nadisna : Derivative :=
  {pair := {first := "nadī",second := "snā"},skill := true}

-- coverage: 8.3.89 | exactBathe | Require ṣ of snā following ni or nadī only in the proficiency sense.
-- reading: 8.3.89 | exactBathe | Kāśikā and Nyāsa apply kauśala to both cases, including expertise in river bathing. | Constituent identities, shared formation, skill reading and root-initial contact. Subsequent ṇatva separate. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.89.htm
theorem exactBathe : RuleExact "8.3.89" bathe BatheSpec := by
  refine ⟨?_,⟨nadisna,by decide⟩,⟨{nadisna with skill := false},by decide⟩⟩
  intro q
  simp [bathe,BatheSpec,change_iff,within_iff,and_assoc]


/-! ## Fixed names and readings
90–94 are explicit nipātanas. Here, exceptionally, we return the
**established stem**, including the adjacent retroflex in the attested
cluster. This is not a general rule advancing a later Tripādī operation.
The entry is the immediate dental stem split into the two constituents
of one formation (normalized IAST), before inflection. Neither bare
phonetic resemblance nor the semantic class alone licenses the entry.
For 93 and 94 we track the source root and distinguish ghañ explicitly.
-/
inductive Use where
  | sutra | lineageFounder | leading | tree | seat | metreName
  | measure | explanation | cloth | other
  deriving DecidableEq

structure Fixed where
  left : String
  right : String
  sameStem : Bool := true
  meaning : Use
  root : String := ""
  affix : String := ""
  out : String

def cluster : List Char → List Char
  | 's' :: 'n' :: rest => 'ṣ' :: 'ṇ' :: rest
  | 's' :: 't' :: rest => 'ṣ' :: 'ṭ' :: rest
  | other => other

def established (left right : String) := left ++ String.mk (cluster right.toList)

def enter (q : Fixed) (pre body : String) (guard : Bool) :=
  q.sameStem && q.left == pre && q.right == body && guard &&
    q.out == established q.left q.right

def Entry (q : Fixed) (pre body : String) :=
  q.sameStem = true ∧ q.left = pre ∧ q.right = body

theorem enter_iff (q : Fixed) (pre body : String) (guard : Bool) :
    enter q pre body guard = true ↔
    Entry q pre body ∧ guard = true ∧ q.out = established pre body := by
  by_cases h : q.left = pre <;> by_cases k : q.right = body <;>
    simp [enter,Entry,h,k,and_assoc]

def thread (q : Fixed) := enter q "prati" "snāta" (q.meaning == .sutra)
def ThreadSpec (q : Fixed) :=
  Entry q "prati" "snāta" ∧ q.meaning = .sutra ∧ q.out = "pratiṣṇāta"

private def pratisnata : Fixed :=
  {left := "prati",right := "snāta",meaning := .sutra,out := "pratiṣṇāta"}

-- coverage: 8.3.90 | exactThread | Return the fixed pratiṣṇāta stem when the designated object is a sūtra.
-- reading: 8.3.90 | exactThread | Kāśikā explains the established expression as purified, keeping the dental form elsewhere outside this prescription. | Constituent spellings in a single stem, sūtra referent and proposed established stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactThread : RuleExact "8.3.90" thread ThreadSpec := by
  refine ⟨?_,⟨pratisnata,by decide⟩,⟨{pratisnata with meaning := .other},by decide⟩⟩
  intro q
  have h : established "prati" "snāta" = "pratiṣṇāta" := by decide
  simp [thread,ThreadSpec,enter_iff,h]

def founder (q : Fixed) := enter q "kapi" "sthala" (q.meaning == .lineageFounder)
def FounderSpec (q : Fixed) :=
  Entry q "kapi" "sthala" ∧ q.meaning = .lineageFounder ∧ q.out = "kapiṣṭhala"

private def kapisthala : Fixed :=
  {left := "kapi",right := "sthala",meaning := .lineageFounder,out := "kapiṣṭhala"}

-- coverage: 8.3.91 | exactFounder | Return kapiṣṭhala in its conventional gotra use, excluding an ordinary monkey's place.
-- reading: 8.3.91 | exactFounder | Kāśikā and Nyāsa take the name of the lineage founder, not the technical descendant category. | Constituent spellings, single-stem analysis and type of referent. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.91.htm
theorem exactFounder : RuleExact "8.3.91" founder FounderSpec := by
  refine ⟨?_,⟨kapisthala,by decide⟩,⟨{kapisthala with meaning := .other},by decide⟩⟩
  intro q
  have h : established "kapi" "sthala" = "kapiṣṭhala" := by decide
  simp [founder,FounderSpec,enter_iff,h]

def leader (q : Fixed) := enter q "pra" "stha" (q.meaning == .leading)
def LeaderSpec (q : Fixed) :=
  Entry q "pra" "stha" ∧ q.meaning = .leading ∧ q.out = "praṣṭha"

private def prastha : Fixed :=
  {left := "pra",right := "stha",meaning := .leading,out := "praṣṭha"}

-- coverage: 8.3.92 | exactLeader | Return praṣṭha for one going in front.
-- reading: 8.3.92 | exactLeader | Kāśikā excludes the sense of a measure or mountain plateau. The fixed reading needs no iṇ trigger. | Two components of the stem, the going-first sense and proposed result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactLeader : RuleExact "8.3.92" leader LeaderSpec := by
  refine ⟨?_,⟨prastha,by decide⟩,⟨{prastha with meaning := .measure},by decide⟩⟩
  intro q
  have h : established "pra" "stha" = "praṣṭha" := by decide
  simp [leader,LeaderSpec,enter_iff,h]

def seat (q : Fixed) :=
  enter q "vi" "stara" (q.root == "stṛ" && [Use.tree,.seat].contains q.meaning)

def SeatSpec (q : Fixed) :=
  Entry q "vi" "stara" ∧ q.root = "stṛ" ∧ (q.meaning = .tree ∨ q.meaning = .seat) ∧
  q.out = "viṣṭara"

private def vistara : Fixed :=
  {left := "vi",right := "stara",root := "stṛ",meaning := .seat,out := "viṣṭara"}

-- coverage: 8.3.93 | exactSeat | Return viṣṭara of vi plus stṛ for a tree or seat.
-- reading: 8.3.93 | exactSeat | Kāśikā excludes ordinary expansion or exposition. | Analysed short-vowel components, source root, denotation and proposed stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactSeat : RuleExact "8.3.93" seat SeatSpec := by
  refine ⟨?_,⟨vistara,by decide⟩,⟨{vistara with meaning := .explanation},by decide⟩⟩
  intro q
  have h : established "vi" "stara" = "viṣṭara" := by decide
  simp [seat,SeatSpec,enter_iff,h,and_assoc]

def metre (q : Fixed) :=
  enter q "vi" "stāra" (q.root == "stṛ" && q.affix == "ghañ" && q.meaning == .metreName)

def MetreSpec (q : Fixed) :=
  Entry q "vi" "stāra" ∧ q.root = "stṛ" ∧ q.affix = "ghañ" ∧
  q.meaning = .metreName ∧ q.out = "viṣṭāra"

private def metric : Fixed :=
  {left := "vi",right := "stāra",root := "stṛ",affix := "ghañ",meaning := .metreName,
   out := "viṣṭāra"}

-- coverage: 8.3.94 | exactMetre | Return long-vowel viṣṭāra in a name of a metre.
-- reading: 8.3.94 | exactMetre | Kāśikā reads vi plus stṛ with ghañ under 3.3.34, distinguishing viṣṭāra from 93's viṣṭara. | Analysed components, root and suffix, metric name use and proposed stem. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.94.htm
theorem exactMetre : RuleExact "8.3.94" metre MetreSpec := by
  refine ⟨?_,⟨metric,by decide⟩,⟨{metric with out := "viṣṭara"},by decide⟩⟩
  intro q
  have h : established "vi" "stāra" = "viṣṭāra" := by decide
  simp [metre,MetreSpec,enter_iff,h,and_assoc]

theorem separateUses :
    seat {vistara with meaning := .tree} = true ∧
    metre {metric with meaning := .cloth} = false ∧
    seat metric = false ∧ metre vistara = false := by decide

end Panini.Certified.Retroflexion
