import Panini.RuleExact
import Panini.Batch.B043

/-!
# Kṛt formations with an upapada, and the end of III.2

We use Kāśikā in the Puṣpā text and specify interpretive choices below.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
* https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/द्वितीयः_पादः

The operation is the individual prescription of a marked kṛt affix,
before resolution with other proposals, marker deletion or sandhi.
A rule expressly limiting the domain of another proposal can also
veto a formation. Additional independent vārttika prescriptions are
outside this step. A negative answer means no *such* event here.

We use the analysis types of B043 on an unrestricted vocabulary.
A root key identifies a dhātu in its relevant sense. It distinguishes
homonyms wherever the commentary does, even before phonological
replacement. E.g. kṛ is karoti, ci is cinoti, dṛś is seeing. The
last sound field concerns the current base including substitutions.
The nominal is the relevant subanta identified by its grammatical
head. A preverb is in the companion field when it alone supplies
the upapada. With a nominal, governing preverbs go in the intervening
chain in surface order. With neither, the companion is bare. The
register includes both Brāhmaṇa and mantra under chandas. These
analyses, semantic roles and the discourse graph are supplied inputs.
-/
namespace Panini.Certified.RecurringActs

open Batch.B043 (Register Role Denotation Companion)

inductive Time where | past | present | future | unspecified
  deriving DecidableEq

inductive Referent where
  | creditor | debtor | sage | deity | plough | pig | other
  deriving DecidableEq

inductive Feature where
  | habit | customary | excellent | name | scripturalRule | restrictedConduct
  | censureFromObject | brickPile | forRitualFire | mouth | debtSecurity
  deriving DecidableEq

/-- 'similarTo' gives directed comparisons intended in this discourse.
The first index designates what is described, the second its standard.
'propertyOf' is the bearer of the property described by a nominal.
'censureFromObject' means the object of this act occasions blame of
the agent. A name, vow or other reading concerns the formation as a
whole. Following words are counted only within this metrical pāda. -/
structure Frame where
  root : String
  last : String := ""
  markers : List String := []
  u : Companion := .bare
  intervening : List String := []
  meaning : Role := .agent
  register : Register := .bhasa
  following : Option (List String) := none
  time : Time := .present
  traits : List Feature := []
  actor : Nat := 0
  nominalId : Nat := 1
  similarTo : List (Nat × Nat) := []
  propertyOf : Option Nat := none
  denotes : Referent := .other
  partOf : Referent := .other
  between : Option (Referent × Referent) := none
  deriving DecidableEq

inductive Part where
  | upapada (u : Companion)
  | preverb (key : String)
  | verb (key : String)
  | krt (affix : String)
  deriving DecidableEq

inductive Decision where
  | grant (parts : List Part)
  | veto (parts : List Part)
  deriving DecidableEq

structure Query where
  f : Frame
  out : Decision

/-- The upapada slot is preserved, including an empty boundary if bare.
The argument r allows the occasional change of root shape. -/
def build (f : Frame) (r a : String) : List Part :=
  .upapada f.u :: (f.intervening.map Part.preverb ++ [.verb r, .krt a])

def attachAs (f : Frame) (r a : String) : Query := ⟨f,.grant (build f r a)⟩
def attach (f : Frame) (a : String) := attachAs f f.root a
def forbid (f : Frame) (a : String) : Query := ⟨f,.veto (build f f.root a)⟩

def offerAs (q : Query) (b : Bool) (r : String) (s : List String) :=
  b && s.any (fun a => q.out == Decision.grant (build q.f r a))
def offer (q : Query) (b : Bool) (s : List String) := offerAs q b q.f.root s
def block (q : Query) (a : String) := q.out == Decision.veto (build q.f q.f.root a)

/-- Inverse analysis of the marked output. -/
def Formation (f : Frame) (r a : String) (xs : List Part) :=
  xs.reverse = .krt a :: .verb r ::
    (f.intervening.reverse.map Part.preverb ++ [.upapada f.u])

def TakesAs (q : Query) (r a : String) :=
  ∃ xs, q.out = .grant xs ∧ Formation q.f r a xs

def Takes (q : Query) (a : String) := TakesAs q q.f.root a
def Bars (q : Query) (a : String) :=
  ∃ xs, q.out = .veto xs ∧ Formation q.f q.f.root a xs

theorem formation_iff (f : Frame) (r a : String) (xs : List Part) :
    Formation f r a xs ↔ xs = build f r a := by
  constructor
  · intro h
    unfold Formation at h
    simpa [build] using congrArg List.reverse h
  · rintro rfl
    simp [Formation,build]

theorem offerAs_iff (q : Query) (b : Bool) (r : String) (s : List String) :
    offerAs q b r s = true ↔ b = true ∧ ∃ a ∈ s, TakesAs q r a := by
  simp [offerAs,List.any_eq_true,TakesAs,formation_iff]

theorem offer_iff (q : Query) (b : Bool) (s : List String) :
    offer q b s = true ↔ b = true ∧ ∃ a ∈ s, Takes q a := by
  exact offerAs_iff q b _ s

theorem block_iff (q : Query) (a : String) : block q a = true ↔ Bars q a := by
  simp [block,Bars,formation_iff]

def Frame.word (f : Frame) := match f.u with
  | .nominal s _ _ => s
  | _ => ""

def has (f : Frame) (t : Feature) := f.traits.contains t
def agent (f : Frame) := f.meaning == .agent
def vedic (f : Frame) := f.register != .bhasa
def companion (f : Frame) := f.u != .bare
def nominal (f : Frame) := match f.u with
  | .nominal .. => true
  | _ => false
def linked (f : Frame) (r : Role) := match f.u with
  | .nominal _ role _ => role == r
  | _ => false

def Agent (f : Frame) := f.meaning = .agent
def Vedic (f : Frame) := f.register = .mantra ∨ f.register = .brahmana
def Nominal (f : Frame) := ∃ s r d, f.u = .nominal s r d
def CompanionSet (f : Frame) := Nominal f ∨ ∃ s, f.u = .preverb s
def Linked (f : Frame) (r : Role) := ∃ s d, f.u = .nominal s r d

theorem agent_iff (f : Frame) : agent f = true ↔ Agent f := by simp [agent,Agent]
theorem vedic_iff (f : Frame) : vedic f = true ↔ Vedic f := by
  cases h : f.register <;> simp [vedic,Vedic,h]
theorem nominal_iff (f : Frame) : nominal f = true ↔ Nominal f := by
  cases h : f.u <;> simp [nominal,Nominal,h]
theorem companion_iff (f : Frame) : companion f = true ↔ CompanionSet f := by
  cases h : f.u <;> simp [companion,CompanionSet,Nominal,h]
theorem linked_iff (f : Frame) (r : Role) : linked f r = true ↔ Linked f r := by
  cases h : f.u <;> simp [linked,Linked,h]

private def obj (s : String) : Companion := .nominal s .object .particular


/-! ## The Vedic vah, viṭ and the change to dugh

The lexical anu-vṛtti here is of vah, not of a specific object case.
The compound with havya has a preceding member even when the compound
begins the pāda, so that a following word makes vah internal. 'none'
is outside a verse pāda, 'some []' is its right edge. -/

def offering (q : Query) := offer q (
  agent q.f && vedic q.f && q.f.root == "vah" &&
  ["kavya","purīṣa","purīṣya"].contains q.f.word) ["ñyuṭ"]

def OfferingSpec (q : Query) :=
  Agent q.f ∧ Vedic q.f ∧ q.f.root = "vah" ∧
  (q.f.word = "kavya" ∨ q.f.word = "purīṣa" ∨ q.f.word = "purīṣya") ∧ Takes q "ñyuṭ"

-- coverage: 3.2.65 | exactOffering | Attach ñyuṭ to Vedic vah with the members kavya, purīṣa and purīṣya.
-- reading: 3.2.65 | exactOffering | Kāśikā Puṣpā and the pinned text have initial ñ. Both subdivisions of chandas qualify. | Lexical upapada, root, register, agent meaning and marked formation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactOffering : RuleExact "3.2.65" offering OfferingSpec := by
  refine ⟨?_, ⟨attach {root := "vah", u := obj "kavya", register := .mantra} "ñyuṭ", by decide⟩,
    ⟨attach {root := "vah", u := obj "kavya"} "ñyuṭ", by decide⟩⟩
  intro q
  simp [offering,OfferingSpec,offer_iff,agent_iff,vedic_iff,List.contains_iff_mem,and_assoc,or_assoc]

def verseEnd (q : Query) := offer q (
  agent q.f && vedic q.f && q.f.root == "vah" && q.f.word == "havya" &&
  q.f.following == some []) ["ñyuṭ"]

def VerseEndSpec (q : Query) :=
  Agent q.f ∧ Vedic q.f ∧ q.f.root = "vah" ∧ q.f.word = "havya" ∧
  q.f.following = some [] ∧ Takes q "ñyuṭ"

-- coverage: 3.2.66 | exactVerseEnd | With havya require the vah formation at the end of the verse pāda for ñyuṭ.
-- reading: 3.2.66 | exactVerseEnd | Kāśikā and Nyāsa interpret antaḥ as the interior of the ṛk pāda. The constraint concerns vah itself. | Havya head, root, register, agent sense and rest of this pāda if in verse. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.66.htm
theorem exactVerseEnd : RuleExact "3.2.66" verseEnd VerseEndSpec := by
  refine ⟨?_, ⟨attach {root := "vah", u := obj "havya", register := .mantra, following := some []} "ñyuṭ", by decide⟩,
    ⟨attach {root := "vah", u := obj "havya", register := .mantra, following := some ["agniḥ"]} "ñyuṭ", by decide⟩⟩
  intro q
  simp [verseEnd,VerseEndSpec,offer_iff,agent_iff,vedic_iff,and_assoc,or_assoc]

def vedicVit (q : Query) := offer q (
  agent q.f && vedic q.f && companion q.f &&
  ["jan janane","janī","ṣaṇu","ṣaṇ","khanu","kram","gam"].contains q.f.root) ["viṭ"]

def VedicVitSpec (q : Query) :=
  Agent q.f ∧ Vedic q.f ∧ CompanionSet q.f ∧
  (q.f.root = "jan janane" ∨ q.f.root = "janī" ∨ q.f.root = "ṣaṇu" ∨
    q.f.root = "ṣaṇ" ∨ q.f.root = "khanu" ∨ q.f.root = "kram" ∨ q.f.root = "gam") ∧ Takes q "viṭ"

-- coverage: 3.2.67 | exactVedicVit | Select Vedic viṭ for both jan and both san entries, khan, kram and gam with a companion.
-- reading: 3.2.67 | exactVedicVit | Kāśikā includes jan janane and janī prādurbhāve, ṣaṇu dāne and ṣaṇ sambhaktau. Supi extends to preverbs. | Lexical root key, subanta or preverb, register and agent analysis. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactVedicVit : RuleExact "3.2.67" vedicVit VedicVitSpec := by
  refine ⟨?_, ⟨attach {root := "ṣaṇu", u := obj "go", register := .mantra} "viṭ", by decide⟩,
    ⟨attach {root := "ṣaṇu", register := .mantra} "viṭ", by decide⟩⟩
  intro q
  simp [vedicVit,VedicVitSpec,offer_iff,agent_iff,vedic_iff,companion_iff,List.contains_iff_mem,and_assoc,or_assoc]

def eat (q : Query) := offer q (
  agent q.f && companion q.f && q.f.root == "ad" && q.f.word != "anna") ["viṭ"]

def EatSpec (q : Query) :=
  Agent q.f ∧ CompanionSet q.f ∧ q.f.root = "ad" ∧ q.f.word ≠ "anna" ∧ Takes q "viṭ"

-- coverage: 3.2.68 | exactEat | Offer viṭ for ad with an upapada other than anna, in either register.
-- reading: 3.2.68 | exactEat | Kāśikā ends the Vedic restriction. The lexical exclusion applies to anna itself. Supi with the extension at 61 follows the pinned anuvṛtti. | Dhātu, agent meaning, companion and its lexical head. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactEat : RuleExact "3.2.68" eat EatSpec := by
  refine ⟨?_, ⟨attach {root := "ad", u := obj "āma"} "viṭ", by decide⟩,
    ⟨attach {root := "ad", u := obj "anna"} "viṭ", by decide⟩⟩
  intro q
  simp [eat,EatSpec,offer_iff,agent_iff,companion_iff,and_assoc,or_assoc]

def rawMeat (q : Query) :=
  agent q.f && q.f.root == "ad" && q.f.word == "kravya" &&
    (offer q true ["viṭ"] || (linked q.f .object && block q "aṇ"))

def RawMeatSpec (q : Query) :=
  Agent q.f ∧ q.f.root = "ad" ∧ q.f.word = "kravya" ∧ (Takes q "viṭ" ∨ (Linked q.f .object ∧ Bars q "aṇ"))

-- coverage: 3.2.69 | exactRawMeat | Prescribe viṭ with kravya and veto the competing object-based aṇ.
-- reading: 3.2.69 | exactRawMeat | Kāśikā reads the repetition as blocking vā sarūpa. Cooked meat has another underlying lexeme and a later replacement. | Underlying upapada before pṛṣodarādi substitutions, role, root, agent analysis and grant or veto. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactRawMeat : RuleExact "3.2.69" rawMeat RawMeatSpec := by
  refine ⟨?_, ⟨attach {root := "ad", u := obj "kravya"} "viṭ", by decide⟩,
    ⟨attach {root := "ad", u := obj "kravya"} "aṇ", by decide⟩⟩
  intro q
  simp [rawMeat,RawMeatSpec,offer_iff,agent_iff,linked_iff,block_iff,and_assoc,or_assoc]

def milk (q : Query) :=
  offerAs q (agent q.f && companion q.f && q.f.root == "duh")
    (q.f.root.dropRight 1 ++ "gh") ["kap"]

def MilkSpec (q : Query) :=
  Agent q.f ∧ CompanionSet q.f ∧ q.f.root = "duh" ∧ TakesAs q "dugh" "kap"

-- coverage: 3.2.70 | exactMilk | Replace the last sound of duh by gh and attach kap when there is an upapada.
-- reading: 3.2.70 | exactMilk | Kāśikā makes gh a substitution for the final. The inherited supi includes preverbs as in the pinned analysis. | Lexical root and companion, agent sense, proposed changed base and suffix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactMilk : RuleExact "3.2.70" milk MilkSpec := by
  refine ⟨?_, ⟨attachAs {root := "duh", u := obj "kāma"} "dugh" "kap", by decide⟩,
    ⟨attach {root := "duh", u := obj "kāma"} "kap", by decide⟩⟩
  intro q
  by_cases h : q.f.root = "duh"
  · simp [milk,MilkSpec,offerAs_iff,companion_iff,agent_iff,h,and_assoc]
    intro _ _
    rfl
  · simp [milk,MilkSpec,offerAs_iff,h]

theorem lexicalSeparation :
    eat (attach {root := "ad", u := obj "kravya"} "viṭ") = true ∧
    rawMeat (forbid {root := "ad", u := obj "kravya"} "aṇ") = true ∧
    rawMeat (forbid {root := "ad", u := obj "kṛttavikṛtta"} "aṇ") = false := by decide


/-! ## Register and the return of the general kvip -/

def avaYaj (q : Query) := offer q (
  agent q.f && q.f.register == .mantra && q.f.u == .preverb "ava" && q.f.root == "yaj") ["ṇvin"]

def AvaYajSpec (q : Query) :=
  Agent q.f ∧ q.f.register = .mantra ∧ q.f.u = .preverb "ava" ∧ q.f.root = "yaj" ∧ Takes q "ṇvin"

-- coverage: 3.2.72 | exactAvaYaj | Attach ṇvin to ava-yaj in the mantra subdivision alone.
-- reading: 3.2.72 | exactAvaYaj | Kāśikā carries the affix and mantra from 71 into the separately stated ava branch. | Governing ava, lexical dhātu, register and intended agency. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactAvaYaj : RuleExact "3.2.72" avaYaj AvaYajSpec := by
  refine ⟨?_, ⟨attach {root := "yaj", u := .preverb "ava", register := .mantra} "ṇvin", by decide⟩,
    ⟨attach {root := "yaj", u := .preverb "ava", register := .brahmana} "ṇvin", by decide⟩⟩
  intro q
  simp [avaYaj,AvaYajSpec,offer_iff,agent_iff,and_assoc,or_assoc]

def upaYaj (q : Query) :=
  agent q.f && q.f.u == .preverb "upa" && q.f.root == "yaj" &&
    (if vedic q.f then offer q true ["vic"] else block q "vic")

def UpaYajSpec (q : Query) :=
  Agent q.f ∧ q.f.u = .preverb "upa" ∧ q.f.root = "yaj" ∧ ((Vedic q.f ∧ Takes q "vic") ∨ (q.f.register = .bhasa ∧ Bars q "vic"))

-- coverage: 3.2.73 | exactUpaYaj | Prescribe vic on Vedic upa-yaj and explicitly block that same derivative in ordinary usage.
-- reading: 3.2.73 | exactUpaYaj | Kāśikā and Padamañjarī treat chandas as including Brāhmaṇa, with a restriction against a generalization of 75. | Upapada, root, register, agent sense and proposed decision. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/द्वितीयः_पादः
theorem exactUpaYaj : RuleExact "3.2.73" upaYaj UpaYajSpec := by
  refine ⟨?_, ⟨attach {root := "yaj", u := .preverb "upa", register := .brahmana} "vic", by decide⟩,
    ⟨attach {root := "yaj", u := .preverb "upa"} "vic", by decide⟩⟩
  intro q
  cases h : q.f.register <;>
    simp [upaYaj,UpaYajSpec,agent_iff,vedic,Vedic,h,offer_iff,block_iff,and_assoc]

def longA (q : Query) := offer q (
  agent q.f && vedic q.f && companion q.f && q.f.last == "ā") ["manin","kvanip","vanip","vic"]

def LongASpec (q : Query) :=
  Agent q.f ∧ Vedic q.f ∧ CompanionSet q.f ∧ q.f.last = "ā" ∧ (Takes q "manin" ∨ Takes q "kvanip" ∨ Takes q "vanip" ∨ Takes q "vic")

-- coverage: 3.2.74 | exactLongA | Attach one of manin, kvanip, vanip and vic on the Vedic ā-final branch with a companion.
-- reading: 3.2.74 | exactLongA | Kāśikā carries vic by ca and admits preverbs. Attested exceptions to the qualifications belong to 75. | Current final sound, dhātu, register, companion analysis and proposed agent formation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactLongA : RuleExact "3.2.74" longA LongASpec := by
  refine ⟨?_, ⟨attach {root := "dā", last := "ā", u := .preverb "su", register := .mantra} "manin", by decide⟩,
    ⟨attach {root := "dā", last := "ā", register := .mantra} "manin", by decide⟩⟩
  intro q
  simp [longA,LongASpec,offer_iff,agent_iff,vedic_iff,companion_iff,and_assoc,or_assoc]

def generalKvip (q : Query) := offer q (
  agent q.f) ["kvip"]

def GeneralKvipSpec (q : Query) :=
  Agent q.f ∧ Takes q "kvip"

-- coverage: 3.2.76 | exactGeneralKvip | Offer kvip for the agent of any dhātu, with or without a companion in both registers.
-- reading: 3.2.76 | exactGeneralKvip | Padamañjarī takes api as allowing absence of an upapada. This general proposal precedes later limits on kvip. | Analyzed dhātu, intended role and proposed marked output. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/द्वितीयः_पादः
theorem exactGeneralKvip : RuleExact "3.2.76" generalKvip GeneralKvipSpec := by
  refine ⟨?_, ⟨attach {root := "sraṃs", u := .nominal "ukhā" .other .particular} "kvip", by decide⟩,
    ⟨attach {root := "sraṃs", u := .nominal "ukhā" .other .particular} "viṭ", by decide⟩⟩
  intro q
  simp [generalKvip,GeneralKvipSpec,offer_iff,agent_iff,and_assoc,or_assoc]

def stand (q : Query) :=
  agent q.f && companion q.f && q.f.root == "sthā" &&
    (offer q true ["ka","kvip"] ||
     (q.f.word == "śam" && q.f.intervening.isEmpty && has q.f .name && block q "ac"))

def StandSpec (q : Query) :=
  Agent q.f ∧ CompanionSet q.f ∧ q.f.root = "sthā" ∧ (Takes q "ka" ∨ Takes q "kvip" ∨
    (q.f.word = "śam" ∧ q.f.intervening = [] ∧ .name ∈ q.f.traits ∧ Bars q "ac"))

-- coverage: 3.2.77 | exactStand | Offer both ka and kvip after sthā with a companion and defeat ac in the śam name overlap.
-- reading: 3.2.77 | exactStand | Padamañjarī on the repetition overriding 14. We take 14 with the inherited unprefixed condition and intransitive sthā. | Lexical standing root, companion, intervening preverbs, naming use, agency and proposed decision. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/द्वितीयः_पादः
theorem exactStand : RuleExact "3.2.77" stand StandSpec := by
  refine ⟨?_, ⟨attach {root := "sthā", u := .preverb "pra"} "ka", by decide⟩,
    ⟨attach {root := "sthā"} "ka", by decide⟩⟩
  intro q
  simp [stand,StandSpec,offer_iff,agent_iff,companion_iff,block_iff,has,and_assoc,or_assoc]

private def shamastha : Frame :=
  {root := "sthā", u := .nominal "śam" .other .particular, traits := [.name]}

theorem standingName :
    stand (attach shamastha "ka") = true ∧ stand (attach shamastha "kvip") = true ∧
    stand (forbid shamastha "ac") = true ∧ stand (attach shamastha "ac") = false ∧
    stand (forbid {shamastha with traits := []} "ac") = false := by decide

/-! ## Habit, comparison, vow and opinion -/

def particular (f : Frame) := match f.u with
  | .nominal _ _ .particular => true
  | _ => false

theorem particular_iff (f : Frame) :
    particular f = true ↔ ∃ s r, f.u = .nominal s r .particular := by
  cases h : f.u with
  | nominal _ _ d => cases d <;> simp [particular,h]
  | _ => simp [particular,h]

def habitual (q : Query) := offer q (
  agent q.f && particular q.f && has q.f .habit) ["ṇini"]

def HabitualSpec (q : Query) :=
  Agent q.f ∧ (∃ s r, q.f.u = .nominal s r .particular) ∧ .habit ∈ q.f.traits ∧ Takes q "ṇini"

-- coverage: 3.2.78 | exactHabitual | Offer ṇini for habitual conduct with a non-class-denoting nominal.
-- reading: 3.2.78 | exactHabitual | Kāśikā takes the repeated supi to exclude a preverb alone. The distinctive habit goes beyond an occasional act. | Subanta and its denotation, disposition of the agent and marked formation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactHabitual : RuleExact "3.2.78" habitual HabitualSpec := by
  refine ⟨?_, ⟨attach {root := "bhuj", u := obj "uṣṇa", traits := [.habit]} "ṇini", by decide⟩,
    ⟨attach {root := "bhuj", u := obj "uṣṇa"} "ṇini", by decide⟩⟩
  intro q
  simp [habitual,HabitualSpec,offer_iff,agent_iff,particular_iff,has,and_assoc,or_assoc]

def comparison (q : Query) := offer q (
  agent q.f && linked q.f .agent && q.f.similarTo.contains (q.f.actor,q.f.nominalId)) ["ṇini"]

def ComparisonSpec (q : Query) :=
  Agent q.f ∧ Linked q.f .agent ∧ (q.f.actor,q.f.nominalId) ∈ q.f.similarTo ∧ Takes q "ṇini"

-- coverage: 3.2.79 | exactComparison | Attach ṇini when the companion denotes the agent used as the standard of comparison.
-- reading: 3.2.79 | exactComparison | Kāśikā compares the suffix agent to the upapada agent. Neither the habit nor the non-class restriction persists. | Nominal role, identities of the nominal and resulting agent, intended comparisons and affix formation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactComparison : RuleExact "3.2.79" comparison ComparisonSpec := by
  refine ⟨?_, ⟨attach {root := "kruś", u := .nominal "uṣṭra" .agent .kind, similarTo := [(0,1)]} "ṇini", by decide⟩,
    ⟨attach {root := "kruś", u := .nominal "uṣṭra" .agent .kind, similarTo := [(1,0)]} "ṇini", by decide⟩⟩
  intro q
  simp [comparison,ComparisonSpec,offer_iff,agent_iff,linked_iff,List.contains_iff_mem,and_assoc,or_assoc]

def vow (q : Query) := offer q (
  agent q.f && nominal q.f && has q.f .scripturalRule && has q.f .restrictedConduct) ["ṇini"]

def VowSpec (q : Query) :=
  Agent q.f ∧ Nominal q.f ∧ .scripturalRule ∈ q.f.traits ∧ .restrictedConduct ∈ q.f.traits ∧ Takes q "ṇini"

-- coverage: 3.2.80 | exactVow | Add ṇini when the formation with a nominal expresses a scripturally prescribed restraint.
-- reading: 3.2.80 | exactVow | Kāśikā takes vrata as śāstrato niyama expressed by the whole, without the two restrictions of 78. | Agent, subanta, conduct restricted to one alternative and its scriptural basis. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactVow : RuleExact "3.2.80" vow VowSpec := by
  refine ⟨?_, ⟨attach {root := "śī", u := .nominal "sthaṇḍila" .other .kind, traits := [.scripturalRule,.restrictedConduct]} "ṇini", by decide⟩,
    ⟨attach {root := "śī", u := .nominal "sthaṇḍila" .other .kind, traits := [.restrictedConduct]} "ṇini", by decide⟩⟩
  intro q
  simp [vow,VowSpec,offer_iff,nominal_iff,agent_iff,has,and_assoc,or_assoc]


def think (q : Query) := offer q (
  agent q.f && nominal q.f && q.f.root == "man IV") ["ṇini"]

def ThinkSpec (q : Query) :=
  Agent q.f ∧ Nominal q.f ∧ q.f.root = "man IV" ∧ Takes q "ṇini"

-- coverage: 3.2.82 | exactThink | Attach ṇini to manyate with a nominal, excluding manute.
-- reading: 3.2.82 | exactThink | Kāśikā interprets the continuing bahulam as selecting the divādi entry. No frequency or reflexivity is required. | Lexical man entry including conjugation class, companion, agent and output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactThink : RuleExact "3.2.82" think ThinkSpec := by
  refine ⟨?_, ⟨attach {root := "man IV", u := obj "darśanīya"} "ṇini", by decide⟩,
    ⟨attach {root := "man VIII", u := obj "darśanīya"} "ṇini", by decide⟩⟩
  intro q
  simp [think,ThinkSpec,offer_iff,nominal_iff,agent_iff,and_assoc,or_assoc]

def selfOpinion (q : Query) := offer q (
  agent q.f && nominal q.f && q.f.root == "man IV" &&
  q.f.propertyOf == some q.f.actor) ["khaś","ṇini"]

def SelfOpinionSpec (q : Query) :=
  Agent q.f ∧ Nominal q.f ∧ q.f.root = "man IV" ∧ q.f.propertyOf = some q.f.actor ∧ (Takes q "khaś" ∨ Takes q "ṇini")

-- coverage: 3.2.83 | exactSelfOpinion | Allow khaś and ṇini when manyate attributes the nominal property to the thinker.
-- reading: 3.2.83 | exactSelfOpinion | Kāśikā retains ṇini by ca. The bearer of the attributed property must coincide with the suffix agent for this pair. | Dhātu, nominal, agent identity and identity of the property bearer in the predication. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactSelfOpinion : RuleExact "3.2.83" selfOpinion SelfOpinionSpec := by
  refine ⟨?_, ⟨attach {root := "man IV", u := obj "paṇḍita", propertyOf := some 0} "khaś", by decide⟩,
    ⟨attach {root := "man IV", u := obj "paṇḍita", propertyOf := some 1} "khaś", by decide⟩⟩
  intro q
  simp [selfOpinion,SelfOpinionSpec,offer_iff,nominal_iff,agent_iff,and_assoc,or_assoc]

theorem otherBearer (f : Frame) (n : Nat) (h : f.propertyOf = some n)
    (hn : n ≠ f.actor) (hm : f.root = "man IV") (hu : Nominal f) (ha : Agent f) :
    think (attach f "ṇini") = true ∧ selfOpinion (attach f "khaś") = false := by
  have ht : Takes (attach f "ṇini") "ṇini" := by
    simp [Takes,TakesAs,formation_iff,attach,attachAs]
  have hg := (agent_iff _).mpr ha
  have hs := (nominal_iff _).mpr hu
  constructor
  · exact (exactThink.iff_spec _).mpr ⟨ha,hu,hm,ht⟩
  · simp [selfOpinion,offer,offerAs,attach,attachAs,h,hn,hg,hs,hm]

/-! ## The past domain

84 transmits a condition rather than issuing a suffix. This is the
scope of the heading before individual reinterpretations or exceptions.
We preserve all preceding requirements, including non-temporal ones.
The local rules below read the time of the root event, not the time at
which a person or thing exists. -/

inductive Requirement where
  | rootTime (time : Time)
  | other (key : String)
  deriving DecidableEq

structure Inheritance where
  chapter : Nat
  quarter : Nat
  rule : Nat
  prior : List Requirement
  result : List Requirement

def transmit (q : Inheritance) :=
  q.chapter == 3 && q.quarter == 2 && (List.range' 85 38).contains q.rule &&
    q.result == q.prior ++ [.rootTime .past]

def Transmits (q : Inheritance) :=
  q.chapter = 3 ∧ q.quarter = 2 ∧ 84 < q.rule ∧ q.rule < 123 ∧
  q.result.reverse = .rootTime .past :: q.prior.reverse

-- coverage: 3.2.84 | exactPastScope | Add the past-root-meaning requirement to the instructions strictly between 3.2.84 and 3.2.123.
-- reading: 3.2.84 | exactPastScope | Kāśikā takes bhūte as an adhikāra on the dhātu meaning up to vartamāne laṭ. This is transmission before special effects in the body. | Rule address and input and proposed output lists of requirements. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactPastScope : RuleExact "3.2.84" transmit Transmits := by
  refine ⟨?_,⟨⟨3,2,122,[],[.rootTime .past]⟩,by decide⟩,
    ⟨⟨3,2,123,[],[.rootTime .past]⟩,by decide⟩⟩
  intro q
  have hs : q.rule ∈ List.range' 85 38 ↔ 84 < q.rule ∧ q.rule < 123 := by
    rw [List.mem_range'_1]
    omega
  have hr : q.result.reverse = .rootTime .past :: q.prior.reverse ↔
      q.result = q.prior ++ [.rootTime .past] := by
    constructor
    · intro h
      simpa using congrArg List.reverse h
    · intro h
      simp [h]
  simp [transmit,Transmits,hs,hr,and_assoc]

def sacrifice (q : Query) := offer q (
  agent q.f && q.f.time == .past && q.f.root == "yaj" && linked q.f .instrument) ["ṇini"]

def SacrificeSpec (q : Query) :=
  Agent q.f ∧ q.f.time = .past ∧ q.f.root = "yaj" ∧ Linked q.f .instrument ∧ Takes q "ṇini"

-- coverage: 3.2.85 | exactSacrifice | Attach ṇini to past yaj with an instrument upapada.
-- reading: 3.2.85 | exactSacrifice | Kāśikā retains ṇini alone. The sacrifice counts as the means to producing the intended result. | Yaj, time of root event, instrument relation including the ritual means and proposed agent output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactSacrifice : RuleExact "3.2.85" sacrifice SacrificeSpec := by
  refine ⟨?_, ⟨attach {root := "yaj", u := .nominal "agniṣṭoma" .instrument .kind, time := .past} "ṇini", by decide⟩,
    ⟨attach {root := "yaj", u := .nominal "agniṣṭoma" .instrument .kind} "ṇini", by decide⟩⟩
  intro q
  simp [sacrifice,SacrificeSpec,offer_iff,agent_iff,linked_iff,and_assoc,or_assoc]

def blame (q : Query) := offer q (
  agent q.f && q.f.time == .past && q.f.root == "han" &&
  linked q.f .object && has q.f .censureFromObject) ["ṇini"]

def BlameSpec (q : Query) :=
  Agent q.f ∧ q.f.time = .past ∧ q.f.root = "han" ∧
  Linked q.f .object ∧ .censureFromObject ∈ q.f.traits ∧ Takes q "ṇini"

-- coverage: 3.2.86 | exactBlame | Attach ṇini for a past killing whose object brings censure on the killer.
-- reading: 3.2.86 | exactBlame | Padamañjarī adopts the kutsita qualification in Kāśikā. The killer is blamed for killing this object. | Dhātu, agent and object roles, time and evaluation of this act. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/द्वितीयः_पादः
theorem exactBlame : RuleExact "3.2.86" blame BlameSpec := by
  refine ⟨?_, ⟨attach {root := "han", u := obj "pitṛvya", time := .past, traits := [.censureFromObject]} "ṇini", by decide⟩,
    ⟨attach {root := "han", u := obj "caura", time := .past} "ṇini", by decide⟩⟩
  intro q
  simp [blame,BlameSpec,offer_iff,agent_iff,linked_iff,has,and_assoc,or_assoc]


/-! ## Niyama with three and four constraints

Padamañjarī 87 explains the contrast using a **different** object
and a **different** time together, e.g. a nonpast puruṣahan. There
is no veto by 87 in that case. It also distinguishes suffixes in
the upapada formation from independent niṣṭhā. The candidate records
whether the nominal is a constituent of the attempted derivative
or a separate word. The latter is never restricted by these rules.

An exact match grants the specified suffix. With a single mismatch,
the limiting rule blocks the competing proposal, except that 89
places no limit on what other objects kṛ can have. With two or more
mismatches, this rule is silent. In particular the local prohibition
on a different object in 87 precedes the Vedic relaxation of 88.
Each query names the candidate being tested independently of the
proposed output, so that a veto of a different formation fails. -/

inductive Linkage where | compound | separate
  deriving DecidableEq

structure Trial where
  q : Query
  candidate : String
  linkage : Linkage := .compound

def grantTrial (f : Frame) (a : String) : Trial := ⟨attach f a,a,.compound⟩
def vetoTrial (f : Frame) (a : String) : Trial := ⟨forbid f a,a,.compound⟩

def localAgent (x : Trial) := x.linkage == .compound && agent x.q.f
def LocalAgent (x : Trial) := x.linkage = .compound ∧ Agent x.q.f

def profile (x : Trial) (strict r c t k : Bool) : Bool :=
  match r,c,t,k with
  | true,true,true,true => offer x.q true ["kvip"]
  | true,false,true,true => strict && block x.q x.candidate
  | false,true,true,true
  | true,true,false,true
  | true,true,true,false => block x.q x.candidate
  | _,_,_,_ => false

/-- Read the restrictions conditionally. Root, upapada and time
determine the affix. Root, upapada and affix determine time. The
remaining two implications fix the root and, in the strict series,
the upapada. -/
def Limits (x : Trial) (strict R C T K : Prop) : Prop :=
  (R ∧ C ∧ T ∧ K ∧ Takes x.q "kvip") ∨
  (((R ∧ C ∧ T ∧ ¬K) ∨ (R ∧ C ∧ K ∧ ¬T) ∨ (C ∧ T ∧ K ∧ ¬R) ∨
      (strict ∧ R ∧ T ∧ K ∧ ¬C)) ∧ Bars x.q x.candidate)

def limit (x : Trial) (strict r c : Bool) :=
  localAgent x && profile x strict r c (x.q.f.time == .past) (x.candidate == "kvip")

def Limited (x : Trial) (strict R C : Prop) : Prop :=
  LocalAgent x ∧ Limits x strict R C (x.q.f.time = .past) (x.candidate = "kvip")

theorem profile_iff (x : Trial) (s r c t k : Bool) :
    profile x s r c t k = true ↔
      Limits x (s = true) (r = true) (c = true) (t = true) (k = true) := by
  cases r <;> cases c <;> cases t <;> cases k <;>
    simp [profile,Limits,offer_iff,block_iff]

theorem limit_iff (x : Trial) (s r c : Bool) :
    limit x s r c = true ↔ Limited x (s = true) (r = true) (c = true) := by
  simp [limit,Limited,localAgent,LocalAgent,profile_iff,agent_iff]

def slay (x : Trial) :=
  linked x.q.f .object && limit x true (x.q.f.root == "han")
    (["brahman","bhrūṇa","vṛtra"].contains x.q.f.word)

def SlaySpec (x : Trial) :=
  Linked x.q.f .object ∧ Limited x True (x.q.f.root = "han")
    (x.q.f.word = "brahman" ∨ x.q.f.word = "bhrūṇa" ∨ x.q.f.word = "vṛtra")

private def pastObject (r s : String) : Frame := {root := r, time := .past, u := obj s}

-- coverage: 3.2.87 | exactSlay | Apply the four-way restriction for past han, the three named objects and kvip to the proposed compound.
-- reading: 3.2.87 | exactSlay | Padamañjarī includes all four limits and leaves independent niṣṭhā intact. The separate bahulam in 88 can later relax the object constraint. | Dhātu, time, object head, agency, compound versus free construction, candidate affix and proposed decision. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/द्वितीयः_पादः
theorem exactSlay : RuleExact "3.2.87" slay SlaySpec := by
  refine ⟨?_,⟨grantTrial (pastObject "han" "vṛtra") "kvip",by decide⟩,
    ⟨grantTrial (pastObject "han" "puruṣa") "kvip",by decide⟩⟩
  intro x
  simp [slay,SlaySpec,linked_iff,limit_iff]

def make (x : Trial) :=
  let su := x.q.f.u == Companion.preverb "su"
  (su || linked x.q.f .object) && limit x false (x.q.f.root == "kṛ")
    (su || ["karman","pāpa","mantra","puṇya"].contains x.q.f.word)

def MakeSpec (x : Trial) :=
  (x.q.f.u = .preverb "su" ∨ Linked x.q.f .object) ∧
  Limited x False (x.q.f.root = "kṛ") (x.q.f.u = .preverb "su" ∨
    x.q.f.word = "karman" ∨ x.q.f.word = "pāpa" ∨
    x.q.f.word = "mantra" ∨ x.q.f.word = "puṇya")

-- coverage: 3.2.89 | exactMake | Enforce the three restrictions on kvip with karoti, su and the four specified objects.
-- reading: 3.2.89 | exactMake | Nyāsa excludes su from the object requirement and omits the restriction on other companions of kṛ. Śāstrakṛt remains possible by 76. | Su as a preverb as in B043, lexical object, root, time, agency, construction and affix under consideration. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.89.htm
theorem exactMake : RuleExact "3.2.89" make MakeSpec := by
  refine ⟨?_,⟨grantTrial {root := "kṛ", u := .preverb "su", time := .past} "kvip",by decide⟩,
    ⟨vetoTrial (pastObject "kṛ" "śāstra") "kvip",by decide⟩⟩
  intro x
  simp [make,MakeSpec,linked_iff,limit_iff]

def press (x : Trial) :=
  linked x.q.f .object && limit x true (x.q.f.root == "suñ") (x.q.f.word == "soma")

def PressSpec (x : Trial) :=
  Linked x.q.f .object ∧ Limited x True (x.q.f.root = "suñ") (x.q.f.word = "soma")

-- coverage: 3.2.90 | exactPress | Enforce the four constraints joining soma as object, sunoti, past time and kvip.
-- reading: 3.2.90 | exactPress | Padamañjarī contrasts aṇ with kvip, surā with soma, purchase with pressing, and nonpast with past. The niyama concerns compound agents. | Object and role, lexical root, event time, suffix role, construction and proposed decision. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/द्वितीयः_पादः
theorem exactPress : RuleExact "3.2.90" press PressSpec := by
  refine ⟨?_,⟨grantTrial (pastObject "suñ" "soma") "kvip",by decide⟩,
    ⟨grantTrial (pastObject "suñ" "surā") "kvip",by decide⟩⟩
  intro x
  simp [press,PressSpec,linked_iff,limit_iff]

def pile (x : Trial) :=
  linked x.q.f .object && limit x true (x.q.f.root == "ci") (x.q.f.word == "agni")

def PileSpec (x : Trial) :=
  Linked x.q.f .object ∧ Limited x True (x.q.f.root = "ci") (x.q.f.word = "agni")

-- coverage: 3.2.91 | exactPile | Enforce all four constraints on the agent formation joining agni as object, ci, past time and kvip.
-- reading: 3.2.91 | exactPile | Padamañjarī rejects iṣṭakā in place of agni, bhṛ in place of ci, another affix or another time. The object-denoting compound is a distinct rule. | Object and role, lexical root, event time, suffix role, construction and proposed decision. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/द्वितीयः_पादः
theorem exactPile : RuleExact "3.2.91" pile PileSpec := by
  refine ⟨?_,⟨grantTrial (pastObject "ci" "agni") "kvip",by decide⟩,
    ⟨grantTrial (pastObject "ci" "iṣṭakā") "kvip",by decide⟩⟩
  intro x
  simp [pile,PileSpec,linked_iff,limit_iff]

theorem restrictionControls :
    slay (vetoTrial (pastObject "han" "puruṣa") "kvip") = true ∧
    slay (vetoTrial {root := "han", u := obj "puruṣa"} "kvip") = false ∧
    slay (vetoTrial (pastObject "han" "vṛtra") "ṇini") = true ∧
    slay {vetoTrial (pastObject "han" "vṛtra") "ktavatu" with linkage := .separate} = false ∧
    make (vetoTrial (pastObject "kṛ" "śāstra") "kvip") = false ∧
    generalKvip (attach (pastObject "kṛ" "śāstra") "kvip") = true ∧
    make (vetoTrial (pastObject "adhī" "mantra") "kvip") = true ∧
    press (vetoTrial (pastObject "suñ" "surā") "kvip") = true ∧
    press (vetoTrial (pastObject "krī" "soma") "kvip") = true ∧
    press (vetoTrial (pastObject "suñ" "soma") "aṇ") = true ∧
    press (vetoTrial {root := "suñ", u := obj "soma", time := .future} "kvip") = true ∧
    pile (vetoTrial (pastObject "bhṛ" "agni") "kvip") = true := by decide


def altar (q : Query) := offer q (
  q.f.meaning == .object && q.f.time == .past && q.f.root == "ci" &&
  linked q.f .object && has q.f .name && has q.f .brickPile && has q.f .forRitualFire) ["kvip"]

def AltarSpec (q : Query) :=
  q.f.meaning = .object ∧ q.f.time = .past ∧ q.f.root = "ci" ∧ Linked q.f .object ∧
  .name ∈ q.f.traits ∧ .brickPile ∈ q.f.traits ∧ .forRitualFire ∈ q.f.traits ∧ Takes q "kvip"

-- coverage: 3.2.92 | exactAltar | Attach object-denoting kvip to past ci with an object companion for a conventional name of the brick fire altar.
-- reading: 3.2.92 | exactAltar | Padamañjarī distinguishes the two karman requirements and excludes a literal flame from agnyākhyā. | Root event and time, nominal role, derivative role, conventional name, material and purpose of the structure. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/द्वितीयः_पादः
theorem exactAltar : RuleExact "3.2.92" altar AltarSpec := by
  refine ⟨?_, ⟨attach {pastObject "ci" "śyena" with meaning := .object, traits := [.name,.brickPile,.forRitualFire]} "kvip", by decide⟩,
    ⟨attach {pastObject "ci" "śyena" with meaning := .object, traits := [.name,.forRitualFire]} "kvip", by decide⟩⟩
  intro q
  simp [altar,AltarSpec,offer_iff,linked_iff,has,and_assoc,or_assoc]

def sell (q : Query) := offer q (
  agent q.f && q.f.time == .past && q.f.root == "krī" &&
  q.f.intervening.getLast? == some "vi" && linked q.f .object && has q.f .censureFromObject) ["ini"]

def SellSpec (q : Query) :=
  Agent q.f ∧ q.f.time = .past ∧ q.f.root = "krī" ∧
  q.f.intervening.getLast? = some "vi" ∧ Linked q.f .object ∧ .censureFromObject ∈ q.f.traits ∧ Takes q "ini"

-- coverage: 3.2.93 | exactSell | Attach ini to past vi-krī for an agent censured on account of the object sold.
-- reading: 3.2.93 | exactSell | Padamañjarī takes the repeated karman as requiring an object whose sale causes blame of the seller. | Lexical krī, prefix chain, past event, agent role, object and social evaluation of that sale. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/द्वितीयः_पादः
theorem exactSell : RuleExact "3.2.93" sell SellSpec := by
  refine ⟨?_, ⟨attach {pastObject "krī" "soma" with intervening := ["vi"], traits := [.censureFromObject]} "ini", by decide⟩,
    ⟨attach {pastObject "krī" "dhānya" with intervening := ["vi"]} "ini", by decide⟩⟩
  intro q
  simp [sell,SellSpec,offer_iff,agent_iff,linked_iff,has,and_assoc,or_assoc]

def see (x : Trial) :=
  localAgent x && linked x.q.f .object && x.q.f.time == .past && x.q.f.root == "dṛś" &&
    (if x.candidate == "kvanip" then offer x.q true ["kvanip"] else block x.q x.candidate)

def SeeSpec (x : Trial) :=
  LocalAgent x ∧ Linked x.q.f .object ∧ x.q.f.time = .past ∧ x.q.f.root = "dṛś" ∧
   ((x.candidate = "kvanip" ∧ Takes x.q "kvanip") ∨
    (x.candidate ≠ "kvanip" ∧ Bars x.q x.candidate))

-- coverage: 3.2.94 | exactSee | In the past object compound with dṛś prescribe kvanip and veto other compound affixes.
-- reading: 3.2.94 | exactSee | Kāśikā and Bālamanoramā exclude the co-listed manin and others as well as aṇ. The independent niṣṭhā construction is untouched. | Root, action time, object, compound or separate construction, agent role, affix and proposed event. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.94.htm
theorem exactSee : RuleExact "3.2.94" see SeeSpec := by
  refine ⟨?_,⟨grantTrial (pastObject "dṛś" "meru") "kvanip",by decide⟩,
    ⟨grantTrial (pastObject "dṛś" "meru") "manin",by decide⟩⟩
  intro x
  by_cases h : x.candidate = "kvanip" <;>
    simp [see,SeeSpec,localAgent,LocalAgent,h,agent_iff,linked_iff,block_iff,offer_iff,and_assoc]

theorem dependentOnly :
    see (vetoTrial (pastObject "dṛś" "paraloka") "aṇ") = true ∧
    see (vetoTrial (pastObject "dṛś" "paraloka") "manin") = true ∧
    see {vetoTrial (pastObject "dṛś" "paraloka") "ktavatu" with linkage := .separate} = false ∧
    see (vetoTrial {root := "dṛś", u := obj "paraloka"} "kvanip") = false := by decide


/-! ## The boundary of the habitual series

At 177 Bālamanoramā explicitly splits dhurvi and dyut. The latter
can have vi, as in the familiar example. The alternative split in
the pinned padaccheda would make vi obligatory. We follow the former,
also consistent with the entries identified in Nyāsa. The grāva key
for the pressing stone is grāvan at the lexical stage. Nominal case
loss and the tuk of grāvastut follow the step here. -/

def characteristic (f : Frame) :=
  agent f && f.time == .present && (has f .habit || has f .customary || has f .excellent)

def Characteristic (f : Frame) :=
  Agent f ∧ f.time = .present ∧
    (.habit ∈ f.traits ∨ .customary ∈ f.traits ∨ .excellent ∈ f.traits)

theorem characteristic_iff (f : Frame) : characteristic f = true ↔ Characteristic f := by
  simp [characteristic,Characteristic,agent_iff,has,and_assoc,or_assoc]

def shine (q : Query) :=
  let r := q.f.root
  if r == "ju" then offerAs q (characteristic q.f) (r.dropRight 1 ++ "ū") ["kvip"]
  else offer q (characteristic q.f &&
    (["bhrāj","bhās","dhurv","dyut","ūrj","pṝ"].contains r ||
     (r == "ṣṭuñ" && q.f.word == "grāvan" && linked q.f .object))) ["kvip"]

def ShineSpec (q : Query) :=
  Characteristic q.f ∧
  ((q.f.root = "ju" ∧ TakesAs q "jū" "kvip") ∨
   ((q.f.root = "bhrāj" ∨ q.f.root = "bhās" ∨ q.f.root = "dhurv" ∨
     q.f.root = "dyut" ∨ q.f.root = "ūrj" ∨ q.f.root = "pṝ" ∨
     (q.f.root = "ṣṭuñ" ∧ q.f.word = "grāvan" ∧ Linked q.f .object)) ∧ Takes q "kvip"))

-- coverage: 3.2.177 | exactShine | Offer kvip to the eight entries under 134, including a lengthened ju and the grāvan object of stu.
-- reading: 3.2.177 | exactShine | Bālamanoramā reads dhurvi and dyut separately. Nyāsa explains the ju lengthening and the stone as the object of praise. | Lexical roots as in the commentaries, upapada and role, present agent and habit, custom or skill with this act. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.177.htm
theorem exactShine : RuleExact "3.2.177" shine ShineSpec := by
  refine ⟨?_,⟨attachAs {root := "ju", traits := [.habit]} "jū" "kvip",by decide⟩,
    ⟨attach {root := "ju", traits := [.habit]} "kvip",by decide⟩⟩
  intro q
  by_cases h : q.f.root = "ju"
  · have hj : "ju".dropRight 1 ++ "ū" = "jū" := by decide
    simp [shine,ShineSpec,h,hj,offerAs_iff,characteristic_iff]
  · simp [shine,ShineSpec,h,offer_iff,characteristic_iff,linked_iff,and_assoc,or_assoc]

theorem finalHabit :
    shine (attach {root := "ṣṭuñ", u := obj "grāvan", traits := [.customary]} "kvip") = true ∧
    shine (attach {root := "ṣṭuñ", traits := [.customary]} "kvip") = false ∧
    shine (attach {root := "dyut", traits := [.excellent]} "kvip") = true ∧
    shine (attach {root := "dyut", u := .preverb "vi"} "kvip") = false := by decide

/-- The two parties can be listed in either order. 'debtSecurity'
records the purpose of the intervention. Mere position between the
same two people is insufficient. -/
def intermediary (f : Frame) :=
  has f .debtSecurity &&
    [some (Referent.creditor,Referent.debtor),some (.debtor,.creditor)].contains f.between

def Intermediary (f : Frame) :=
  .debtSecurity ∈ f.traits ∧
   (f.between = some (.creditor,.debtor) ∨ f.between = some (.debtor,.creditor))

theorem intermediary_iff (f : Frame) : intermediary f = true ↔ Intermediary f := by
  simp [intermediary,Intermediary,has]

def surety (q : Query) := offer q (
  agent q.f && q.f.time == .present && q.f.root == "bhū" &&
  (has q.f .name || intermediary q.f)) ["kvip"]

def SuretySpec (q : Query) :=
  Agent q.f ∧ q.f.time = .present ∧ q.f.root = "bhū" ∧
  (.name ∈ q.f.traits ∨ Intermediary q.f) ∧ Takes q "kvip"

-- coverage: 3.2.179 | exactSurety | Give bhū kvip in a name or for one who intervenes to secure a debt.
-- reading: 3.2.179 | exactSurety | Padamañjarī restricts antara to the temporary mediator securing trust between debtor and creditor. The requirement in 134 has ended. | Present agency, lexical bhū, naming status or parties and purpose of the intervention. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/द्वितीयः_पादः
theorem exactSurety : RuleExact "3.2.179" surety SuretySpec := by
  refine ⟨?_, ⟨attach {root := "bhū", u := .preverb "prati", between := some (.debtor,.creditor), traits := [.debtSecurity]} "kvip", by decide⟩,
    ⟨attach {root := "bhū", u := .preverb "prati", between := some (.debtor,.creditor)} "kvip", by decide⟩⟩
  intro q
  simp [surety,SuretySpec,offer_iff,agent_iff,has,intermediary_iff,and_assoc,or_assoc]

def governor (f : Frame) : Option String :=
  f.intervening.getLast?.or (match f.u with
    | .preverb w => some w
    | _ => none)

def nonName (q : Query) := offer q (
  agent q.f && q.f.time == .present && q.f.root == "bhū" &&
  [some "vi", some "pra", some "sam"].contains (governor q.f) && !has q.f .name) ["ḍu"]

def NonNameSpec (q : Query) :=
  Agent q.f ∧ q.f.time = .present ∧ q.f.root = "bhū" ∧
  (governor q.f = some "vi" ∨ governor q.f = some "pra" ∨ governor q.f = some "sam") ∧
  .name ∉ q.f.traits ∧ Takes q "ḍu"

-- coverage: 3.2.180 | exactNonName | Give present bhū after vi, pra and sam the marked suffix ḍu outside a designation.
-- reading: 3.2.180 | exactNonName | Kāśikā contrasts the general expression vibhu with the name Vibhū. The extra mitadru group is an independent vārttika. | Present role, root, governing preverb and name status of the derivative. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactNonName : RuleExact "3.2.180" nonName NonNameSpec := by
  refine ⟨?_, ⟨attach {root := "bhū", u := .preverb "vi"} "ḍu", by decide⟩,
    ⟨attach {root := "bhū", u := .preverb "vi", traits := [.name]} "ḍu", by decide⟩⟩
  intro q
  simp [nonName,NonNameSpec,offer_iff,agent_iff,List.contains_iff_mem,has,and_assoc,or_assoc]

theorem vibhuContrast :
    let f : Frame := {root := "bhū", u := .preverb "vi"}
    let g := {f with traits := [.name]}
    nonName (attach f "ḍu") = true ∧ surety (attach f "kvip") = false ∧
    nonName (attach g "ḍu") = false ∧ surety (attach g "kvip") = true := by decide


/-! ## Object and instrument as meanings of the derivative

Following Nyāsa and Padamañjarī at 181 we distinguish a lexical
relation with no temporal specialization (dhātrī) from a present
assertion. The heading vartamāne in the pinned data is thus not
an event constraint in 181 on this reading. For 182–186 we use the
pinned present construction with the Kāśikā's role analysis. The
role is expressed by the derivative itself. In particular, a word
denoting an instrument beside the root will not suffice.

Lexical keys in 182 are the Kāśikā entries. Dāp cuts, śasu injures,
yu mixes, yujir joins, ṣṭuñ praises, tud pains, ṣiñ binds, ṣic
pours, mih sprinkles, pat moves, daṃś bites, ṇah binds. We keep the
nasal in daṃś here, following Padamañjarī. In 184 ṛ denotes motion,
lūñ cutting, dhū shaking (vidhūnana), ṣū impelling, khanu digging,
ṣah endurance, and car moving or eating. -/

def nurse (q : Query) := offer q (
  q.f.meaning == .object && ["dheṭ","ḍudhāñ"].contains q.f.root) ["ṣṭran"]

def NurseSpec (q : Query) :=
  q.f.meaning = .object ∧ (q.f.root = "dheṭ" ∨ q.f.root = "ḍudhāñ") ∧ Takes q "ṣṭran"

-- coverage: 3.2.181 | exactNurse | Give ṣṭran to dhayati and dadhāti when the derivative denotes the object.
-- reading: 3.2.181 | exactNurse | Nyāsa explicitly reads the action-object relation without temporal specialization. Karman is the suffix meaning and need not be an upapada. | Dheṭ pāne or ḍudhāñ dhāraṇapoṣaṇayoḥ, derivative role and marked suffix. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.181.htm
theorem exactNurse : RuleExact "3.2.181" nurse NurseSpec := by
  refine ⟨?_, ⟨attach {root := "dheṭ", meaning := .object, time := .unspecified} "ṣṭran", by decide⟩,
    ⟨attach {root := "dheṭ", u := obj "stana", time := .unspecified} "ṣṭran", by decide⟩⟩
  intro q
  simp [nurse,NurseSpec,offer_iff,List.contains_iff_mem,and_assoc,or_assoc]

def instrument (q : Query) := offer q (
  q.f.time == .present && q.f.meaning == .instrument &&
  ["dāp","ṇīñ","śasu","yu","yujir","ṣṭuñ","tud","ṣiñ","ṣic","mih","pat","daṃś","ṇah"].contains q.f.root) ["ṣṭran"]

def InstrumentSpec (q : Query) :=
  q.f.time = .present ∧ q.f.meaning = .instrument ∧
  (q.f.root = "dāp" ∨ q.f.root = "ṇīñ" ∨ q.f.root = "śasu" ∨ q.f.root = "yu" ∨
   q.f.root = "yujir" ∨ q.f.root = "ṣṭuñ" ∨ q.f.root = "tud" ∨ q.f.root = "ṣiñ" ∨
   q.f.root = "ṣic" ∨ q.f.root = "mih" ∨ q.f.root = "pat" ∨ q.f.root = "daṃś" ∨
   q.f.root = "ṇah") ∧ Takes q "ṣṭran"

-- coverage: 3.2.182 | exactInstrument | Give instrument-denoting ṣṭran to the thirteen lexical entries beginning with dāp.
-- reading: 3.2.182 | exactInstrument | Kāśikā list with the pinned present heading. Padamañjarī excludes daip and yuj samādhau and preserves the nasal in daṃś. | Dhātupāṭha identity including the sense, root time, role of derivative and output. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/द्वितीयः_पादः
theorem exactInstrument : RuleExact "3.2.182" instrument InstrumentSpec := by
  refine ⟨?_, ⟨attach {root := "yujir", meaning := .instrument} "ṣṭran", by decide⟩,
    ⟨attach {root := "yuj samādhau", meaning := .instrument} "ṣṭran", by decide⟩⟩
  intro q
  simp [instrument,InstrumentSpec,offer_iff,List.contains_iff_mem,and_assoc,or_assoc]

def purifying (f : Frame) := ["pūṅ","pūñ"].contains f.root
def Purifying (f : Frame) := f.root = "pūṅ" ∨ f.root = "pūñ"
theorem purifying_iff (f : Frame) : purifying f = true ↔ Purifying f := by
  simp [purifying,Purifying]

def mouth (q : Query) := offer q (
  q.f.time == .present && q.f.meaning == .instrument && purifying q.f &&
  has q.f .mouth && [Referent.plough,.pig].contains q.f.partOf) ["ṣṭran"]

def MouthSpec (q : Query) :=
  q.f.time = .present ∧ q.f.meaning = .instrument ∧ Purifying q.f ∧
  .mouth ∈ q.f.traits ∧ (q.f.partOf = .plough ∨ q.f.partOf = .pig) ∧ Takes q "ṣṭran"

-- coverage: 3.2.183 | exactMouth | Offer ṣṭran for the instrumental front of a plough or snout of a pig with either pū root.
-- reading: 3.2.183 | exactMouth | Padamañjarī specifies the mouth, excluding other parts such as an ear. The plough and pig are possessors of that part. | Pūṅ or pūñ, present root event, instrument sense, part and whole. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/द्वितीयः_पादः
theorem exactMouth : RuleExact "3.2.183" mouth MouthSpec := by
  refine ⟨?_, ⟨attach {root := "pūṅ", meaning := .instrument, partOf := .pig, traits := [.mouth]} "ṣṭran", by decide⟩,
    ⟨attach {root := "pūṅ", meaning := .instrument, partOf := .pig} "ṣṭran", by decide⟩⟩
  intro q
  simp [mouth,MouthSpec,offer_iff,List.contains_iff_mem,has,purifying_iff,and_assoc,or_assoc]

def tools (q : Query) := offer q (
  q.f.time == .present && q.f.meaning == .instrument &&
  ["ṛ","lūñ","dhū","ṣū","khanu","ṣah","car"].contains q.f.root) ["itra"]

def ToolsSpec (q : Query) :=
  q.f.time = .present ∧ q.f.meaning = .instrument ∧
  (q.f.root = "ṛ" ∨ q.f.root = "lūñ" ∨ q.f.root = "dhū" ∨ q.f.root = "ṣū" ∨
   q.f.root = "khanu" ∨ q.f.root = "ṣah" ∨ q.f.root = "car") ∧ Takes q "itra"

-- coverage: 3.2.184 | exactTools | Attach the whole affix itra to seven entries for the instrument role.
-- reading: 3.2.184 | exactTools | Kāśikā with Nyāsa on the unmarked dhū and ṣū, excluding dhūñ, ṣūñ and ṣūṅ. The initial i belongs to the affix. | Lexical root including markers and sense, present event and derivative role. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.184.htm
theorem exactTools : RuleExact "3.2.184" tools ToolsSpec := by
  refine ⟨?_, ⟨attach {root := "ṣū", meaning := .instrument} "itra", by decide⟩,
    ⟨attach {root := "ṣūṅ", meaning := .instrument} "itra", by decide⟩⟩
  intro q
  simp [tools,ToolsSpec,offer_iff,List.contains_iff_mem,and_assoc,or_assoc]

def purifier (q : Query) := offer q (
  q.f.time == .present && q.f.meaning == .instrument && purifying q.f && has q.f .name) ["itra"]

def PurifierSpec (q : Query) :=
  q.f.time = .present ∧ q.f.meaning = .instrument ∧ Purifying q.f ∧
  .name ∈ q.f.traits ∧ Takes q "itra"

-- coverage: 3.2.185 | exactPurifier | Give itra to either pū root when the whole instrumental derivative is a designation.
-- reading: 3.2.185 | exactPurifier | Kāśikā includes both pūṅ and pūñ and takes the naming condition on the whole expression. | Lexical root, present event, derivative role and naming use. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactPurifier : RuleExact "3.2.185" purifier PurifierSpec := by
  refine ⟨?_, ⟨attach {root := "pūñ", meaning := .instrument, traits := [.name]} "itra", by decide⟩,
    ⟨attach {root := "pūñ", meaning := .instrument} "itra", by decide⟩⟩
  intro q
  simp [purifier,PurifierSpec,offer_iff,has,purifying_iff,and_assoc,or_assoc]

def sacred (q : Query) := offer q (
  q.f.time == .present && purifying q.f &&
  [(Referent.sage,Role.instrument),(.deity,.agent)].contains (q.f.denotes,q.f.meaning)) ["itra"]

def SacredSpec (q : Query) :=
  q.f.time = .present ∧ Purifying q.f ∧
  ((q.f.denotes = .sage ∧ q.f.meaning = .instrument) ∨
   (q.f.denotes = .deity ∧ q.f.meaning = .agent)) ∧ Takes q "itra"

-- coverage: 3.2.186 | exactSacred | Offer itra on both pū roots in the two ordered pairings of sage with instrument and deity with agent.
-- reading: 3.2.186 | exactSacred | Kāśikā reads ṛṣi as the instrumental seer. The alternative identification with a Vedic mantra reported in Padamañjarī is separate. | Lexical root, present event, referent and role of the derivative. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactSacred : RuleExact "3.2.186" sacred SacredSpec := by
  refine ⟨?_, ⟨attach {root := "pūṅ", denotes := .deity} "itra", by decide⟩,
    ⟨attach {root := "pūṅ", denotes := .deity, meaning := .instrument} "itra", by decide⟩⟩
  intro q
  simp [sacred,SacredSpec,offer_iff,List.contains_iff_mem,purifying_iff,and_assoc,or_assoc]

theorem pairedRoles :
    sacred (attach {root := "pūñ", denotes := .sage, meaning := .instrument} "itra") = true ∧
    sacred (attach {root := "pūñ", denotes := .sage} "itra") = false ∧
    sacred (attach {root := "pūṅ", denotes := .deity} "itra") = true ∧
    purifier (attach {root := "pūṅ", denotes := .deity} "itra") = false ∧
    mouth (attach {root := "pūñ", meaning := .instrument, partOf := .plough, traits := [.mouth]} "ṣṭran") = true ∧
    instrument (attach {root := "daip", meaning := .instrument} "ṣṭran") = false ∧
    tools (attach {root := "dhūñ", meaning := .instrument} "itra") = false := by decide

/-- Selection of kta by the time of the root. The marker list contains
units of it designation, so a single ñ differs from an initial ñi.
The roles of kta, in particular the restrictions of 3.4.69–72, are
resolved separately. This is the positive addition described by
Kāśikā, before any assessment of competition with past niṣṭhā. -/

def presentKta (q : Query) := offer q (
  q.f.time == .present && q.f.markers.contains "ñi") ["kta"]

def PresentKtaSpec (q : Query) :=
  q.f.time = .present ∧ "ñi" ∈ q.f.markers ∧ Takes q "kta"

-- coverage: 3.2.187 | exactPresentKta | Offer kta for present meaning from every dhātu marked by ñi.
-- reading: 3.2.187 | exactPresentKta | Kāśikā prescribes present kta where the past niṣṭhā provision would not suffice. Semantic assignment of kta takes place separately. | Root, it designation units, root time and proposed suffix attachment. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactPresentKta : RuleExact "3.2.187" presentKta PresentKtaSpec := by
  refine ⟨?_, ⟨attach {root := "mid", markers := ["ñi","ā"]} "kta", by decide⟩,
    ⟨attach {root := "mid", markers := ["ñi","ā"], time := .past} "kta", by decide⟩⟩
  intro q
  simp [presentKta,PresentKtaSpec,offer_iff,List.contains_iff_mem,and_assoc,or_assoc]

theorem separateMarker :
    presentKta (attach {root := "kṛ", markers := ["ñ"]} "kta") = false ∧
    presentKta (attach {root := "dhṛṣ", markers := ["ñi","ā"]} "ktavatu") = false := by decide

theorem sameRootDifferentRoles :
    let f : Frame := {root := "ṣṭuñ", u := obj "grāvan", traits := [.habit]}
    let g := {f with meaning := .instrument}
    shine (attach f "kvip") = true ∧ shine (attach g "kvip") = false ∧
    instrument (attach f "ṣṭran") = false ∧ instrument (attach g "ṣṭran") = true := by decide

end Panini.Certified.RecurringActs
