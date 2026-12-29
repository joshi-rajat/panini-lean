import Panini.RuleExact
import Panini.Batch.B063

/-!
# Absolutive formations and the end of the verbal suffix section

The pinned text supplies the numbering. Primary readings and examples follow
the [Kāśikā](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/), with
[Padamañjarī](https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/चतुर्थः_पादः) and
[Bālamanoramā](https://sa.wikisource.org/wiki/सिद्धान्तकौमुदी_(बालमनोरमा_उत्तर-४)) for scope and special cases.

## The suffix and the accompanying verb

41–66 propose a marked suffix after an actual verbal base, preserving
the entire preverb sequence and lexical address. Root names distinguish
the entries used here. The numeric part of the address retains arbitrary
lexical identities even in a class of homonyms. Prefixes here come from
the grammatical analysis before preverb sandhi and intervening augments.

The upapada is supplied by the construction analysis. A morphological
case refers to the uncompounded form, a semantic role to the underlying
relation. These differ e.g. in 47. Following the Kāśikā and Padamañjarī
on 3.4.26 and 3.4.47 these absolutives express the action. Compounding
options under 2.2.21–22, lyap, the independent ktvā possibility through
vā asarūpa where distinct actions permit it, and final sounds are
separate operations. We examine each clause's own suffixes here.

At 34–45 the accompanying occurrence uses the same dhātu. See
Padamañjarī 34 and 37 on two descriptions of the same action. The
correspondence is independent of inflection, as in the finite and
participial examples at 42. For 46 itself we check the companion against
a recorded ṇamul formation. The record identifies its authentic source,
since the same visible suffix can also come from e.g. 22 or 47.
-/
namespace Panini.Certified.Absolutives

open Batch

inductive Root where
  | bandh | nash | vah | shush | purIntrans | grah | damsh
  | pid | rudh | karsati | krshati | vish | pat | pad | skand
  | asThrow | trsh | dish | krny | bhu
  | shak | dhrsh | jna | gla | ghat | rabh | labh | kram | sah | arh
  | gai | gang | vac | stha | jan | plu | shlish | shing | sit | vas | ruh | jiryati
  | dashGive | han | vidKnow | dvish
  | other
  deriving DecidableEq

structure Verb where
  key : Root
  index : Nat := 0
  pre : List String := []
  deriving DecidableEq

inductive Suffix where | namul | ktva | tumun | other (key : Nat)
  deriving DecidableEq

inductive Piece where
  | pre (word : String)
  | dhatu (key : Root) (index : Nat)
  | krt (a : Suffix)
  deriving DecidableEq

inductive Sense where | action | agent | object | other
  deriving DecidableEq

structure Candidate where
  verb : Verb
  meaning : Sense := .action
  word : List Piece

def attach (v : Verb) (a : Suffix) :=
  v.pre.map Piece.pre ++ [.dhatu v.key v.index,.krt a]

def selectSuffix (c : Candidate) (choices : List Suffix) :=
  c.meaning == .action && choices.any (fun a => attach c.verb a == c.word)

def Takes (c : Candidate) (a : Suffix) :=
  c.meaning = .action ∧
    c.word = (c.verb.pre.map Piece.pre ++ [.dhatu c.verb.key c.verb.index]) ++ [.krt a]

theorem select_iff (c : Candidate) (as : List Suffix) :
    selectSuffix c as = true ↔ ∃ a ∈ as, Takes c a := by
  simp [selectSuffix,Takes,List.any_eq_true,attach,List.append_assoc,
    eq_comm (a := c.word),and_assoc,and_left_comm,and_comm]

def namul (c : Candidate) := selectSuffix c [.namul]

theorem namul_iff (c : Candidate) : namul c = true ↔ Takes c .namul := by
  simp [namul,select_iff]

private def form (r : Root) (s : Suffix := .namul) (pre : List String := []) : Candidate :=
  {verb := {key := r,pre},word := pre.map Piece.pre ++ [.dhatu r 0,.krt s]}

structure Occurrence where
  verb : Verb
  agent : Nat
  event : Nat
  deriving DecidableEq

structure Pair where
  c : Candidate
  agent : Nat
  event : Nat
  main : Option Occurrence

def echo (p : Pair) :=
  p.main.any fun m =>
    (m.verb.key,m.verb.index) == (p.c.verb.key,p.c.verb.index) &&
    (m.agent,m.event) == (p.agent,p.event)

def Echo (p : Pair) :=
  ∃ m, p.main = some m ∧ m.verb.key = p.c.verb.key ∧
    m.verb.index = p.c.verb.index ∧ m.agent = p.agent ∧ m.event = p.event

theorem echo_iff (p : Pair) : echo p = true ↔ Echo p := by
  cases h : p.main <;> simp [h,echo,Echo,and_assoc]

/-- The proposed accompanying verb is part of the query. An absent
or different companion cannot discharge the requirement. -/
structure Source where
  p : Pair
  chapter : Nat
  quarter : Nat
  rule : Nat

def correspondence (s : Source) :=
  s.chapter == 3 && s.quarter == 4 && (List.range' 34 12).contains s.rule &&
    namul s.p.c && echo s.p

def CorrespondenceSpec (s : Source) :=
  s.chapter = 3 ∧ s.quarter = 4 ∧ 34 ≤ s.rule ∧ s.rule ≤ 45 ∧
  Takes s.p.c .namul ∧ Echo s.p

private def same (r : Root) : Pair :=
  ⟨form r,1,2,some ⟨{key := r},1,2⟩⟩

-- coverage: 3.4.46 | exactCorrespondence | Require the same verbal entry to accompany a ṇamul formation of 3.4.34–45 in the shared action.
-- reading: 3.4.46 | exactCorrespondence | Kāśikā yathāvidhi with Bālamanoramā 3367 delimiting the twelve sources and Padamañjarī on the common action. | Suffix introduction history, complete marked formation, proposed accompanying use, lexical addresses and event and agent references. | https://sa.wikisource.org/wiki/सिद्धान्तकौमुदी_(बालमनोरमा_उत्तर-४)
theorem exactCorrespondence : RuleExact "3.4.46" correspondence CorrespondenceSpec := by
  refine ⟨?_,⟨⟨same .bandh,3,4,41⟩,by decide⟩,
    ⟨⟨{same .bandh with main := none},3,4,41⟩,by decide⟩⟩
  intro s
  simp only [correspondence,CorrespondenceSpec,Bool.and_eq_true,beq_iff_eq,
    List.contains_iff_mem,List.mem_range',namul_iff,echo_iff,and_assoc]
  have h : (∃ i, i < 12 ∧ s.rule = 34 + i) ↔ 34 ≤ s.rule ∧ s.rule ≤ 45 := by
    constructor
    · rintro ⟨i,h,d⟩; omega
    · rintro ⟨h,k⟩; exact ⟨s.rule-34,by omega,by omega⟩
  simp [h,and_assoc]

inductive Role where | agent | object | instrument | recipient | source | locus | other
  deriving DecidableEq

inductive Naming where | knot | other
  deriving DecidableEq

structure Binding where
  p : Pair
  word : String
  role : Role
  name : Option Naming := none
  standards : List String := []

def inGroup (q : Binding) := echo q.p && namul q.p.c
def InGroup (q : Binding) := Echo q.p ∧ Takes q.p.c .namul

theorem group_iff (q : Binding) : inGroup q = true ↔ InGroup q := by
  simp [inGroup,InGroup,echo_iff,namul_iff]

def bindAt (q : Binding) :=
  q.p.c.verb.key == .bandh && q.role == .locus && inGroup q

def BindSpec (q : Binding) :=
  q.p.c.verb.key = .bandh ∧ q.role = .locus ∧ InGroup q

private def wheel : Binding := {p := same .bandh,word := "cakra",role := .locus}

-- coverage: 3.4.41 | exactBind | Attach ṇamul to bandh with an upapada denoting the locus, under the accompanying-verb requirement.
-- reading: 3.4.41 | exactBind | Kāśikā treating adhikaraṇa as the role of the companion, prior to any naming extension. | Upapada role, verbal uses with addresses and event links and proposed marked word. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactBind : RuleExact "3.4.41" bindAt BindSpec := by
  refine ⟨?_,⟨wheel,by decide⟩,⟨{wheel with role := .instrument},by decide⟩⟩
  intro q
  simp [bindAt,BindSpec,group_iff,and_assoc]

def named (q : Binding) :=
  q.p.c.verb.key == .bandh && q.name == some .knot && inGroup q

def NamedSpec (q : Binding) :=
  q.p.c.verb.key = .bandh ∧ q.name = some .knot ∧ InGroup q

private def kraunca : Binding :=
  {p := same .bandh,word := "krauñca",role := .other,name := some .knot}

-- coverage: 3.4.42 | exactNamed | Attach ṇamul to bandh in a name of a particular binding even without a locative relation.
-- reading: 3.4.42 | exactNamed | Kāśikā bandha-viśeṣa names with Padamañjarī on the extension outside adhikaraṇa and the common requirement of 46. | Denotation of the name, verb, proposed main use with event and agent and marked word. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactNamed : RuleExact "3.4.42" named NamedSpec := by
  refine ⟨?_,⟨kraunca,by decide⟩,⟨{kraunca with name := some .other},by decide⟩⟩
  intro q
  simp [named,NamedSpec,group_iff,and_assoc]

def twoAgents (q : Binding) :=
  (["jīva","puruṣa"].zip [Root.nash,.vah]).contains (q.word,q.p.c.verb.key) &&
  q.role == .agent && inGroup q

def TwoAgentsSpec (q : Binding) :=
  ((q.word = "jīva" ∧ q.p.c.verb.key = .nash) ∨
    (q.word = "puruṣa" ∧ q.p.c.verb.key = .vah)) ∧ q.role = .agent ∧ InGroup q

private def jiva : Binding := {p := same .nash,word := "jīva",role := .agent}

-- coverage: 3.4.43 | exactTwoAgents | Attach ṇamul for agent jīva with naś or agent puruṣa with vah in the shared action.
-- reading: 3.4.43 | exactTwoAgents | Kāśikā yathāsaṃkhya with the pinned jīva, corroborated by the explicit jīvo and puruṣa examples. | Companion lexeme and semantic role, verbal addresses, agent and event references and formation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactTwoAgents : RuleExact "3.4.43" twoAgents TwoAgentsSpec := by
  refine ⟨?_,⟨jiva,by decide⟩,⟨{jiva with p := same .vah},by decide⟩⟩
  intro q
  simp [twoAgents,TwoAgentsSpec,group_iff,List.zip,and_assoc]

def upright (q : Binding) :=
  q.role == .agent && q.word == "ūrdhva" &&
  [Root.shush,.purIntrans].contains q.p.c.verb.key && inGroup q

def UprightSpec (q : Binding) :=
  q.role = .agent ∧ q.word = "ūrdhva" ∧
  (q.p.c.verb.key = .shush ∨ q.p.c.verb.key = .purIntrans) ∧ InGroup q

private def pot : Binding := {p := same .purIntrans,word := "ūrdhva",role := .agent}

-- coverage: 3.4.44 | exactUpright | Attach ṇamul to śuṣ or the pūr of pūryate with ūrdhva denoting the agent.
-- reading: 3.4.44 | exactUpright | Kāśikā carrying agent status from 43, Padamañjarī upright tree and upturned jar, with 46. | Companion lemma and role, verbal uses with event and agent, proposed formation. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/चतुर्थः_पादः
theorem exactUpright : RuleExact "3.4.44" upright UprightSpec := by
  refine ⟨?_,⟨pot,by decide⟩,⟨{pot with role := .object},by decide⟩⟩
  intro q
  simp [upright,UprightSpec,group_iff,and_assoc]

def comparison (q : Binding) :=
  q.standards.contains q.word && [Role.object,.agent].contains q.role && inGroup q

def ComparisonSpec (q : Binding) :=
  q.word ∈ q.standards ∧ (q.role = .object ∨ q.role = .agent) ∧ InGroup q

private def ghee : Binding :=
  {p := same .other,word := "ghṛta",role := .object,standards := ["ghṛta"]}

-- coverage: 3.4.45 | exactComparison | Attach ṇamul with the standard of comparison as object or agent in the shared action.
-- reading: 3.4.45 | exactComparison | Kāśikā taking ca to retain the agent alongside the object. The comparison is with this upapada. | Analyzed comparison standards for the modifier, companion identity and role, verbal uses and marked word. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactComparison : RuleExact "3.4.45" comparison ComparisonSpec := by
  refine ⟨?_,⟨ghee,by decide⟩,⟨{ghee with standards := ["suvarṇa"]},by decide⟩⟩
  intro q
  simp [comparison,ComparisonSpec,group_iff,and_assoc]


/-!
## From instrumental upapadas to the accusative group

Padamañjarī 47 and Bālamanoramā 3368 restore the earlier action
of the same agent at this point. We test the two phase ranks in the
intended temporal analysis, independent of word order. For 47 the
instrumental is morphological. The radish, instrument in the principal
act of eating, is itself what gets bitten. We do not demand that
the companion be instrumental *to biting*. For 48 object IDs refer
to the actual participants and can designate a whole group.

The verbs are supplied with lexically distinguished root and preverb
history. The last preverb is the one immediately governing the base.
The degree of haste, comparison of lengths, anatomical classification,
and distribution over entities or events are aspects of the semantic
analysis of this particular construction.
-/
inductive Dimension where | length | time | other
  deriving DecidableEq

inductive Loss where | survives | fatal
  deriving DecidableEq

inductive Intensity where | whole | partialArea | none
  deriving DecidableEq

inductive Construal where
  | injureLiving | closeContact | haste | ordinary
  deriving DecidableEq

structure Earlier where
  c : Candidate
  agent : Nat
  mainAgent : Nat
  time : Nat
  mainTime : Nat
  gramCase : Option B063.Case := none
  lemma : String := ""
  role : Role := .other
  object : Option Nat := none
  mainObject : Option Nat := none
  construal : Construal := .ordinary
  measured : Option Dimension := none
  limb : Option Loss := none
  suffering : Intensity := .none

def anterior (e : Earlier) :=
  e.agent == e.mainAgent && decide (e.time + 1 ≤ e.mainTime)

def Anterior (e : Earlier) := e.agent = e.mainAgent ∧ e.time < e.mainTime

def gerund (e : Earlier) := anterior e && namul e.c
def Gerund (e : Earlier) := Anterior e ∧ Takes e.c .namul

theorem anterior_iff (e : Earlier) : anterior e = true ↔ Anterior e := by
  simp [anterior,Anterior]
  omega

theorem gerund_iff (e : Earlier) : gerund e = true ↔ Gerund e := by
  simp [gerund,Gerund,anterior_iff,namul_iff]

def preverb (v : Verb) (p : String) := v.pre.getLast? == some p
def Governed (v : Verb) (p : String) := ∃ ws, v.pre = ws ++ [p]

theorem preverb_iff (v : Verb) (p : String) :
    preverb v p = true ↔ Governed v p := by
  simp [preverb,Governed,List.getLast?_eq_some_iff]

private def earlier (c : Candidate) : Earlier :=
  {c,agent := 1,mainAgent := 1,time := 0,mainTime := 1}

def bite (e : Earlier) :=
  e.c.verb.key == .damsh && preverb e.c.verb "upa" &&
    e.gramCase == some .instr && gerund e

def BiteSpec (e : Earlier) :=
  e.c.verb.key = .damsh ∧ Governed e.c.verb "upa" ∧
  e.gramCase = some .instr ∧ Gerund e

private def radish : Earlier :=
  {earlier (form .damsh .namul ["upa"]) with
    gramCase := some .instr,lemma := "mūlaka",role := .object}

-- coverage: 3.4.47 | exactBite | Attach ṇamul to upa-daṃś with the instrumental companion and a later action of the same agent.
-- reading: 3.4.47 | exactBite | Bālamanoramā 3368 on resumed priority and the distinction between the overt case and the semantic object of biting. | Root and prefix history, case before compounding, action ranks, agent IDs and proposed word. | https://sa.wikisource.org/wiki/सिद्धान्तकौमुदी_(बालमनोरमा_उत्तर-४)
theorem exactBite : RuleExact "3.4.47" bite BiteSpec := by
  refine ⟨?_,⟨radish,by decide⟩,⟨{radish with time := 1},by decide⟩⟩
  intro e
  simp [bite,BiteSpec,gerund_iff,preverb_iff,and_assoc]

def injury (e : Earlier) :=
  e.gramCase == some .instr && e.construal == .injureLiving &&
  e.object.any (fun obj => e.mainObject == some obj) && gerund e

def InjurySpec (e : Earlier) :=
  e.gramCase = some .instr ∧ e.construal = .injureLiving ∧
  (∃ id, e.object = some id ∧ e.mainObject = some id) ∧ Gerund e

private def herd : Earlier :=
  {earlier (form .han .namul ["upa"]) with
    gramCase := some .instr,lemma := "daṇḍa",construal := .injureLiving,
    object := some 5,mainObject := some 5}

-- coverage: 3.4.48 | exactInjury | Attach ṇamul with an instrumental when the earlier injury to a living being shares its object with the main action.
-- reading: 3.4.48 | exactInjury | Kāśikā prāṇyupaghāta with actual object identity, in the same-agent earlier-action group of 47. | Case, contextual sense, object references for both verbs, agent and phase references, base and result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactInjury : RuleExact "3.4.48" injury InjurySpec := by
  refine ⟨?_,⟨herd,by decide⟩,⟨{herd with object := some 6},by decide⟩⟩
  intro e
  cases h : e.object <;> simp [injury,InjurySpec,h,gerund_iff,and_assoc]

def twoCases (e : Earlier) :=
  [some B063.Case.instr,some .loc].contains e.gramCase && gerund e

def TwoCases (e : Earlier) :=
  (e.gramCase = some .instr ∨ e.gramCase = some .loc) ∧ Gerund e

theorem twoCases_iff (e : Earlier) : twoCases e = true ↔ TwoCases e := by
  simp [twoCases,TwoCases,gerund_iff]

def upaThree (e : Earlier) :=
  preverb e.c.verb "upa" && [Root.pid,.rudh,.karsati].contains e.c.verb.key &&
  twoCases e

def UpaSpec (e : Earlier) :=
  Governed e.c.verb "upa" ∧
  (e.c.verb.key = .pid ∨ e.c.verb.key = .rudh ∨ e.c.verb.key = .karsati) ∧
  TwoCases e

private def pull (r : Root) : Earlier :=
  {earlier (form r .namul ["upa"]) with gramCase := some .loc,lemma := "pāṇi"}

-- coverage: 3.4.49 | exactUpa | Attach ṇamul with instrumental or locative to upa governing pīḍ, rudh or the kṛṣ of karṣati.
-- reading: 3.4.49 | exactUpa | Padamañjarī distributing upa over all three, specifically bhvādi karṣati and excluding tudādi kṛṣati. | Lexical entry, prefix sequence, case, prior same-agent pair and proposed marked formation. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/चतुर्थः_पादः
theorem exactUpa : RuleExact "3.4.49" upaThree UpaSpec := by
  refine ⟨?_,⟨pull .karsati,by decide⟩,⟨pull .krshati,by decide⟩⟩
  intro e
  simp [upaThree,UpaSpec,preverb_iff,twoCases_iff,and_assoc]

def close (e : Earlier) := e.construal == .closeContact && twoCases e
def CloseSpec (e : Earlier) := e.construal = .closeContact ∧ TwoCases e

private def hair : Earlier :=
  {earlier (form .grah) with
    gramCase := some .instr,lemma := "keśa",construal := .closeContact}

-- coverage: 3.4.50 | exactClose | Attach ṇamul with instrumental or locative where close proximity is conveyed.
-- reading: 3.4.50 | exactClose | Kāśikā samāsatti as proximity, carrying both cases from 49 for arbitrary roots. | Construction meaning, case, agent and action ranks, verbal identity and complete candidate. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactClose : RuleExact "3.4.50" close CloseSpec := by
  refine ⟨?_,⟨hair,by decide⟩,⟨{hair with gramCase := some .acc},by decide⟩⟩
  intro e
  simp [close,CloseSpec,twoCases_iff]

def lengthMeasure (e : Earlier) := e.measured == some .length && twoCases e
def LengthSpec (e : Earlier) := e.measured = some .length ∧ TwoCases e

private def fingers : Earlier :=
  {earlier (form .karsati .namul ["ud"]) with
    gramCase := some .loc,lemma := "dvyaṅgula",measured := some .length}

-- coverage: 3.4.51 | exactLength | Attach ṇamul with instrumental or locative when the specified measure is length.
-- reading: 3.4.51 | exactLength | Kāśikā restricting pramāṇa to āyāma, with the two morphological cases and general verbal scope. | Measured dimension, case, agent and phase ranks, verbal base and proposed formation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactLength : RuleExact "3.4.51" lengthMeasure LengthSpec := by
  refine ⟨?_,⟨fingers,by decide⟩,⟨{fingers with measured := some .time},by decide⟩⟩
  intro e
  simp [lengthMeasure,LengthSpec,twoCases_iff]

def rushFrom (e : Earlier) :=
  e.construal == .haste && e.role == .source && gerund e
def RushFromSpec (e : Earlier) :=
  e.construal = .haste ∧ e.role = .source ∧ Gerund e

private def bed : Earlier :=
  {earlier (form .stha .namul ["ud"]) with
    role := .source,lemma := "śayyā",construal := .haste,gramCase := some .abl}

-- coverage: 3.4.52 | exactRushFrom | Attach ṇamul with the source of separation as upapada when haste is conveyed.
-- reading: 3.4.52 | exactRushFrom | Kāśikā parīpsā as haste and apādāna as a semantic role. | Source analysis, event sense, verbal base, same-agent chronology and marked proposal. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactRushFrom : RuleExact "3.4.52" rushFrom RushFromSpec := by
  refine ⟨?_,⟨bed,by decide⟩,⟨{bed with role := .other},by decide⟩⟩
  intro e
  simp [rushFrom,RushFromSpec,gerund_iff,and_assoc]

def secondCase (e : Earlier) := e.gramCase == some .acc && gerund e
def SecondCase (e : Earlier) := e.gramCase = some .acc ∧ Gerund e

theorem second_iff (e : Earlier) : secondCase e = true ↔ SecondCase e := by
  simp [secondCase,SecondCase,gerund_iff]

def rushAcc (e : Earlier) := e.construal == .haste && secondCase e
def RushAccSpec (e : Earlier) := e.construal = .haste ∧ SecondCase e

private def stick : Earlier :=
  {earlier (form .grah) with gramCase := some .acc,lemma := "yaṣṭi",construal := .haste}

-- coverage: 3.4.53 | exactRushAcc | Attach ṇamul with the accusative companion in haste without the source restriction.
-- reading: 3.4.53 | exactRushAcc | Kāśikā carrying parīpsā while introducing the accusative branch. | Morphological case, intended haste, action and agent references, verb and candidate. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactRushAcc : RuleExact "3.4.53" rushAcc RushAccSpec := by
  refine ⟨?_,⟨stick,by decide⟩,⟨{stick with construal := .ordinary},by decide⟩⟩
  intro e
  simp [rushAcc,RushAccSpec,second_iff]

/- `limb` contains the ordinary diagnostic of loss only for words
denoting a technical svāṅga in the given use. The Kāśikā at 54 asks
whether the bearer can live without that part. At 55 it is the whole
part that suffers, which also admits a vital part such as the head. -/
def nonvital (e : Earlier) := e.limb == some .survives && secondCase e
def NonvitalSpec (e : Earlier) := e.limb = some .survives ∧ SecondCase e

private def brow : Earlier :=
  {earlier (form .other .namul ["vi"]) with
    gramCase := some .acc,lemma := "bhrū",limb := some .survives}

-- coverage: 3.4.54 | exactNonvital | Attach ṇamul when the accusative denotes a svāṅga whose loss can be survived.
-- reading: 3.4.54 | exactNonvital | Kāśikā adhruva by survival criterion, keeping accusative and dropping the condition of haste. | Technical svāṅga classification and effect of loss, case, prior same-agent pair and marked proposal. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactNonvital : RuleExact "3.4.54" nonvital NonvitalSpec := by
  refine ⟨?_,⟨brow,by decide⟩,⟨{brow with lemma := "śiras",limb := some .fatal},by decide⟩⟩
  intro e
  simp [nonvital,NonvitalSpec,second_iff]

def distress (e : Earlier) :=
  e.limb.isSome && e.suffering == .whole && secondCase e
def DistressSpec (e : Earlier) :=
  (∃ loss, e.limb = some loss) ∧ e.suffering = .whole ∧ SecondCase e

private def chest : Earlier :=
  {earlier (form .other .namul ["prati"]) with
    gramCase := some .acc,lemma := "uras",limb := some .fatal,suffering := .whole}

-- coverage: 3.4.55 | exactDistress | Attach ṇamul for an accusative body part suffering throughout, even if vital.
-- reading: 3.4.55 | exactDistress | Kāśikā sarvato vibādhana and Padamañjarī on pari, preserving svāṅga and accusative. | Injury extent, anatomical status, case, temporal and agent references and proposed marked formation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactDistress : RuleExact "3.4.55" distress DistressSpec := by
  refine ⟨?_,⟨chest,by decide⟩,⟨{chest with suffering := .partialArea},by decide⟩⟩
  intro e
  cases h : e.limb <;> simp [distress,DistressSpec,second_iff,h,and_assoc]


/-!
## Completing the accusative group

For 56 the quantification is over things or the repetition is of an
activity. Repetition of an actual expression depends also on the later
compound choice. For 57 the root's action must interrupt another:
the two adjacent occurrences of the latter activity are indexed by the
same activity ID, with the modifier intervening in time. The interval is
that designated by the accusative complement. Merely spending time
shooting arrows before going somewhere does not interrupt the going.
-/
inductive Scope where | everyItem | restricted
  deriving DecidableEq

inductive Aspect where | repeated | single
  deriving DecidableEq

structure Distribution where
  e : Earlier
  things : Scope
  occurrences : Aspect

def entry (d : Distribution) :=
  [Root.vish,.pat,.pad,.skand].contains d.e.c.verb.key &&
  (d.things == .everyItem || d.occurrences == .repeated) && secondCase d.e

def EntrySpec (d : Distribution) :=
  (d.e.c.verb.key = .vish ∨ d.e.c.verb.key = .pat ∨
    d.e.c.verb.key = .pad ∨ d.e.c.verb.key = .skand) ∧
  (d.things = .everyItem ∨ d.occurrences = .repeated) ∧ SecondCase d.e

private def everyHouse : Distribution :=
  ⟨{earlier (form .vish .namul ["anu","pra"]) with
      gramCase := some .acc,lemma := "geha"},.everyItem,.single⟩

-- coverage: 3.4.56 | exactEntry | Attach ṇamul to viś, pat, pad or skand with an accusative under total distribution or recurrence.
-- reading: 3.4.56 | exactEntry | Kāśikā assigning vyāpti to entities and āsevā to action, before any compound-dependent doubling. | Root, accusative, scope and aspect, agent and phase ranks and proposed formation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactEntry : RuleExact "3.4.56" entry EntrySpec := by
  refine ⟨?_,⟨everyHouse,by decide⟩,
    ⟨{everyHouse with things := .restricted},by decide⟩⟩
  intro d
  simp [entry,EntrySpec,second_iff,and_assoc]

structure Interval where
  e : Earlier
  mainActivity : Nat
  preceding : Option (Nat × Nat)

def interrupt (q : Interval) :=
  [Root.asThrow,.trsh].contains q.e.c.verb.key && q.e.measured == some .time &&
  q.preceding.any (fun p => p.1 == q.mainActivity && decide (p.2 < q.e.time)) &&
    secondCase q.e

def InterruptSpec (q : Interval) :=
  (q.e.c.verb.key = .asThrow ∨ q.e.c.verb.key = .trsh) ∧
  q.e.measured = some .time ∧
  (∃ t, q.preceding = some (q.mainActivity,t) ∧ t < q.e.time) ∧ SecondCase q.e

private def watering : Interval :=
  ⟨{earlier (form .asThrow .namul ["ati"]) with
     time := 1,mainTime := 3,gramCase := some .acc,lemma := "dvyaha",measured := some .time},
    8,some (8,0)⟩

-- coverage: 3.4.57 | exactInterrupt | Attach ṇamul to as in the throwing entry or tṛṣ for an interruption with an accusative interval of time.
-- reading: 3.4.57 | exactInterrupt | Kāśikā and Padamañjarī interpreting kriyāntara as the interval separating two performances of the principal act. | The interval's adjacent activity IDs and times, dimension of the accusative, earlier action and proposed marked word. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/चतुर्थः_पादः
theorem exactInterrupt : RuleExact "3.4.57" interrupt InterruptSpec := by
  refine ⟨?_,⟨watering,by decide⟩,⟨{watering with preceding := some (9,0)},by decide⟩⟩
  intro q
  cases h : q.preceding with
  | none => simp [interrupt,InterruptSpec,h]
  | some pair =>
    rcases pair with ⟨a,t⟩
    simp [interrupt,InterruptSpec,h,second_iff,and_assoc]

def byName (e : Earlier) :=
  e.lemma == "nāman" &&
  ((e.c.verb.key == .dish && preverb e.c.verb "ā") || e.c.verb.key == .grah) &&
  secondCase e

def ByNameSpec (e : Earlier) :=
  e.lemma = "nāman" ∧
  ((e.c.verb.key = .dish ∧ Governed e.c.verb "ā") ∨ e.c.verb.key = .grah) ∧
  SecondCase e

private def namagraha : Earlier :=
  {earlier (form .grah) with gramCase := some .acc,lemma := "nāman"}

-- coverage: 3.4.58 | exactByName | Attach ṇamul with accusative nāman to ā-diś or grah.
-- reading: 3.4.58 | exactByName | Padamañjarī applies ā specifically to diś and carries the accusative condition. | Upapada lemma, case, root and preverbs, earlier action of the same agent, marked result. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/चतुर्थः_पादः
theorem exactByName : RuleExact "3.4.58" byName ByNameSpec := by
  refine ⟨?_,⟨namagraha,by decide⟩,⟨{namagraha with c := form .dish},by decide⟩⟩
  intro e
  simp [byName,ByNameSpec,preverb_iff,second_iff,and_assoc]

/-!
## Both suffixes from 59 through 64

The explicit pair in 59 continues through 64 and licenses either
suffix. In particular, 61 does not distribute one suffix to each
root in order. The object of dissatisfaction in 59 is the way
the news is told. The content itself may be welcome. Word keys
for tiryak and anvak are citation forms before external voicing.
-/
def alternatives (e : Earlier) :=
  anterior e && selectSuffix e.c [.ktva,.namul]

def Alternatives (e : Earlier) := Anterior e ∧ (Takes e.c .ktva ∨ Takes e.c .namul)

theorem alternatives_iff (e : Earlier) : alternatives e = true ↔ Alternatives e := by
  simp [alternatives,Alternatives,anterior_iff,select_iff,or_and_right,exists_or]

structure Report where
  e : Earlier
  indeclinable : Bool
  delivery : Option Nat
  wanted : Nat

def delivery (q : Report) :=
  q.indeclinable && q.e.c.verb.key == .krny &&
  q.delivery.any (fun way => way != q.wanted) && alternatives q.e

def DeliverySpec (q : Report) :=
  q.indeclinable = true ∧ q.e.c.verb.key = .krny ∧
  (∃ way, q.delivery = some way ∧ way ≠ q.wanted) ∧ Alternatives q.e

private def quiet : Report :=
  ⟨{earlier (form .krny) with lemma := "nīcais"},true,some 1,2⟩

-- coverage: 3.4.59 | exactDelivery | Offer ktvā or ṇamul to kṛñ with an indeclinable when a report is made in an unintended manner.
-- reading: 3.4.59 | exactDelivery | Padamañjarī places the mismatch on the manner of announcement. Both explicitly licensed suffixes precede compounding. | Avyaya status, actual reporting manner if any, intended manner, earlier action and proposed marked formation. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/चतुर्थः_पादः
theorem exactDelivery : RuleExact "3.4.59" delivery DeliverySpec := by
  refine ⟨?_,⟨quiet,by decide⟩,⟨{quiet with wanted := 1},by decide⟩⟩
  intro q
  cases h : q.delivery <;> simp [delivery,DeliverySpec,h,alternatives_iff,and_assoc]

inductive Reading where | completion | compliance | other
  deriving DecidableEq

structure Use where
  e : Earlier
  meaning : Reading

def finish (q : Use) :=
  q.e.lemma == "tiryak" && q.e.c.verb.key == .krny &&
  q.meaning == .completion && alternatives q.e

def FinishSpec (q : Use) :=
  q.e.lemma = "tiryak" ∧ q.e.c.verb.key = .krny ∧ q.meaning = .completion ∧
  Alternatives q.e

private def tiryak : Use :=
  ⟨{earlier (form .krny .ktva) with lemma := "tiryak"},.completion⟩

-- coverage: 3.4.60 | exactFinish | Offer ktvā or ṇamul to kṛñ with tiryak in the sense of bringing something to completion.
-- reading: 3.4.60 | exactFinish | Kāśikā apavarga as completion, carrying both suffixes and the base from 59. | Companion, reading in context, prior same-agent pair, preverbs, root and proposed result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactFinish : RuleExact "3.4.60" finish FinishSpec := by
  refine ⟨?_,⟨tiryak,by decide⟩,⟨{tiryak with meaning := .other},by decide⟩⟩
  intro q
  simp [finish,FinishSpec,alternatives_iff,and_assoc]

/- The history concerns the actual suffix of the upapada. The tas
class includes the tasi in mukhatas. A verbal ending accidentally
spelled tas has no such status. For 62 nā and nāñ are the two
forms from 5.2.27. We use the full dhā meaning class of suffixes,
including substitutes and further derivatives with this meaning
(Padamañjarī on dhaMuÑ and the related ḍa). A change means acquisition
of the quality predicated by that upapada. -/
inductive Origin where
  | tas | na | nany | division (entry : Nat) | other
  deriving DecidableEq

structure Derived where
  e : Earlier
  lastAffix : Option Origin
  qualityBefore : Bool := false
  qualityAfter : Bool := false

def both (e : Earlier) :=
  [Root.krny,.bhu].contains e.c.verb.key && alternatives e

def Both (e : Earlier) :=
  (e.c.verb.key = .krny ∨ e.c.verb.key = .bhu) ∧ Alternatives e

theorem both_iff (e : Earlier) : both e = true ↔ Both e := by
  simp [both,Both,alternatives_iff]

def tasLimb (q : Derived) :=
  q.e.limb.isSome && q.lastAffix == some .tas && both q.e

def TasSpec (q : Derived) :=
  (∃ loss, q.e.limb = some loss) ∧ q.lastAffix = some .tas ∧ Both q.e

private def face : Derived :=
  {e := {earlier (form .bhu .ktva) with lemma := "mukha",limb := some .fatal},
   lastAffix := some .tas}

-- coverage: 3.4.61 | exactTas | Offer either ktvā or ṇamul to each of kṛñ and bhū with a body-part expression bearing the tas suffix.
-- reading: 3.4.61 | exactTas | Kāśikā rejects one-to-one pairing of roots and suffixes. Padamañjarī requires the actual tas derivation. | Technical svāṅga status, final affix identity, same-agent earlier verb and candidate formation. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/चतुर्थः_पादः
theorem exactTas : RuleExact "3.4.61" tasLimb TasSpec := by
  refine ⟨?_,⟨face,by decide⟩,⟨{face with lastAffix := none},by decide⟩⟩
  intro q
  cases h : q.e.limb <;> simp [tasLimb,TasSpec,h,both_iff,and_assoc]

def changeClass : Origin → Bool
  | .na | .nany | .division _ => true
  | _ => false

def become (q : Derived) :=
  q.lastAffix.any changeClass && !q.qualityBefore && q.qualityAfter && both q.e

def BecomeSpec (q : Derived) :=
  (q.lastAffix = some .na ∨ q.lastAffix = some .nany ∨
    ∃ n, q.lastAffix = some (.division n)) ∧
  q.qualityBefore = false ∧ q.qualityAfter = true ∧ Both q.e

private def divided : Derived :=
  {e := {earlier (form .krny) with lemma := "dvidhā"},
   lastAffix := some (.division 0),qualityAfter := true}

-- coverage: 3.4.62 | exactBecome | Offer ktvā or ṇamul to kṛñ and bhū with a nā or dhā-class derivative in the sense of newly acquiring a property.
-- reading: 3.4.62 | exactBecome | Kāśikā and Padamañjarī require an actual suffix, including both nā forms and the full dhā semantic family, and the cvi change. | Upapada derivation and suffix class, earlier and later state of the property, verbal use and proposed outcome. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/चतुर्थः_पादः
theorem exactBecome : RuleExact "3.4.62" become BecomeSpec := by
  refine ⟨?_,⟨divided,by decide⟩,⟨{divided with qualityBefore := true},by decide⟩⟩
  intro q
  cases h : q.lastAffix with
  | none => simp [become,BecomeSpec,h]
  | some x => cases x <;> simp [become,BecomeSpec,h,changeClass,both_iff,and_assoc]

def silence (e : Earlier) :=
  e.lemma == "tūṣṇīm" && e.c.verb.key == .bhu && alternatives e

def SilenceSpec (e : Earlier) :=
  e.lemma = "tūṣṇīm" ∧ e.c.verb.key = .bhu ∧ Alternatives e

private def silent : Earlier := {earlier (form .bhu) with lemma := "tūṣṇīm"}

-- coverage: 3.4.63 | exactSilence | Offer ktvā and ṇamul to bhū with tūṣṇīm, excluding the preceding kṛñ option.
-- reading: 3.4.63 | exactSilence | Kāśikā on bhū alone with the stated upapada and both inherited affixes. | Lexical key of the companion, earlier action of the same participant, base and proposed marked form. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactSilence : RuleExact "3.4.63" silence SilenceSpec := by
  refine ⟨?_,⟨silent,by decide⟩,⟨{silent with c := form .krny},by decide⟩⟩
  intro e
  simp [silence,SilenceSpec,alternatives_iff,and_assoc]

def comply (q : Use) :=
  q.e.lemma == "anvak" && q.e.c.verb.key == .bhu &&
  q.meaning == .compliance && alternatives q.e

def ComplySpec (q : Use) :=
  q.e.lemma = "anvak" ∧ q.e.c.verb.key = .bhu ∧
  q.meaning = .compliance ∧ Alternatives q.e

private def anvak : Use := ⟨{silent with lemma := "anvak"},.compliance⟩

-- coverage: 3.4.64 | exactComply | Offer ktvā and ṇamul to bhū with anvak when accommodating another's wishes.
-- reading: 3.4.64 | exactComply | Kāśikā distinguishing conformity to another's wishes from merely standing behind someone. | Upapada citation, meaning, earlier action and agent, root and result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactComply : RuleExact "3.4.64" comply ComplySpec := by
  refine ⟨?_,⟨anvak,by decide⟩,⟨{anvak with meaning := .other},by decide⟩⟩
  intro q
  simp [comply,ComplySpec,alternatives_iff,and_assoc]


/-!
## Infinitives

At 65 the term artha extends only asti to predicates of existence.
The first ten are lexical entries, including jñā even though it is
missing from one list of examples. Padamañjarī supplies jānāti and
contrasts the skill adjectives admitted separately under 66.
Neither a purposive reading from 3.3.10 nor a test for earlier time
is required. At 66 sufficient capacity differs both from a prohibition
by alam and from a mere abundance of food.
-/
inductive Predicate where
  | verb (v : Verb)
  | nominal (name : String)
  | particle (name : String)
  deriving DecidableEq

inductive ReadingOfAlam where | capability | prohibition | other
  deriving DecidableEq

inductive Degree where | enough | deficient | unspecified
  deriving DecidableEq

structure Infinitive where
  c : Candidate
  governing : Predicate
  existential : Bool := false
  reading : ReadingOfAlam := .other
  degree : Degree := .unspecified

def ten := [Root.shak,.dhrsh,.jna,.gla,.ghat,.rabh,.labh,.kram,.sah,.arh]

def verbAllows (i : Infinitive) :=
  match i.governing with
  | .verb v => (ten.contains v.key || i.existential) && selectSuffix i.c [.tumun]
  | _ => false

def InfinitiveSpec (i : Infinitive) :=
  ∃ v, i.governing = .verb v ∧
  (v.key = .shak ∨ v.key = .dhrsh ∨ v.key = .jna ∨ v.key = .gla ∨ v.key = .ghat ∨
   v.key = .rabh ∨ v.key = .labh ∨ v.key = .kram ∨ v.key = .sah ∨ v.key = .arh ∨
   i.existential = true) ∧ Takes i.c .tumun

private def knows : Infinitive :=
  {c := form .other .tumun,governing := .verb {key := .jna}}

-- coverage: 3.4.65 | exactInfinitive | Attach tumun to any root governed by śak, dhṛṣ, jñā, glā, ghaṭ, rabh, labh, kram, sah, arh or a verb of existence.
-- reading: 3.4.65 | exactInfinitive | Padamañjarī extending only asti by meaning, with bhāva and no restriction to purposive actions. | Lexical governing predicate, use as an existential, infinitival base, intended sense and marked formation. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/चतुर्थः_पादः
theorem exactInfinitive : RuleExact "3.4.65" verbAllows InfinitiveSpec := by
  refine ⟨?_,⟨knows,by decide⟩,
    ⟨{knows with governing := .nominal "kuśala"},by decide⟩⟩
  intro i
  cases h : i.governing <;>
    simp [verbAllows,h,ten,InfinitiveSpec,select_iff,or_assoc]

def sufficient (i : Infinitive) :=
  (i.reading,i.degree) == (.capability,.enough) && selectSuffix i.c [.tumun]

def SufficientSpec (i : Infinitive) :=
  i.reading = .capability ∧ i.degree = .enough ∧ Takes i.c .tumun

private def capable : Infinitive :=
  {knows with governing := .particle "alam",reading := .capability,degree := .enough}

-- coverage: 3.4.66 | exactSufficient | Attach tumun with a governing word conveying sufficient capability.
-- reading: 3.4.66 | exactSufficient | Kāśikā and Padamañjarī require both sufficiency and capability, including verbal and nonverbal upapadas. | Degree and contextual sense of the governing expression, infinitival base and proposed action formation. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/चतुर्थः_पादः
theorem exactSufficient : RuleExact "3.4.66" sufficient SufficientSpec := by
  refine ⟨?_,⟨capable,by decide⟩,
    ⟨{capable with reading := .prohibition},by decide⟩⟩
  intro i
  simp [sufficient,SufficientSpec,select_iff,and_assoc]

/-!
## Roles of affixes

A role is the meaning expressed by the affix. The proposed output
now includes the meaning to assign. We distinguish operation as such
(bhāva) from each of the six kārakas and from other meanings.
The default in 67 fills a gap in a kṛt prescription. The history
records whether the introducing clause had itself specified a meaning.
Other role assignments, including subsequent exceptions to the
default, are evaluated by their own rules.

For 69–72 we distinguish an intrinsically intransitive entry from
a transitive entry used with its object outside the intended meaning.
The latter is effectively intransitive for the object versus action
choice. See Padamañjarī 71–72 on prakṛtaṃ devadattena and the use
of motion verbs without intended objects.
-/
inductive Denoted where
  | action | agent | object | instrument | recipient | source | locus | other
  deriving DecidableEq

inductive Mode where
  | lat | lit | lut | lrt | letVedic | lot | lang | ling | lung | lrng
  deriving DecidableEq

inductive Affix where
  | kta | krtya (id : Nat) | khalSense (id : Nat)
  | unadi (id : Nat) | otherKrt (id : Nat)
  | lakara (l : Mode) | other (id : Nat)
  deriving DecidableEq

inductive Valency where
  | intransitive | objectIntended | objectUnintended
  deriving DecidableEq

inductive Phase where | beginning | other
  deriving DecidableEq

structure Assignment where
  affix : Affix
  result : Denoted
  prescribed : Option Denoted := none
  valency : Valency := .intransitive
  root : Root := .other
  motion : Bool := false
  ingestion : Bool := false
  focus : Phase := .other
  past : Bool := false

def isKrt : Affix → Bool
  | .lakara _ | .other _ => false
  | _ => true

def Krt (a : Affix) :=
  a = .kta ∨ (∃ n, a = .krtya n) ∨ (∃ n, a = .khalSense n) ∨
    (∃ n, a = .unadi n) ∨ ∃ n, a = .otherKrt n

def supply (q : Assignment) : Option Denoted :=
  if isKrt q.affix && q.prescribed.isNone then some .agent else none

def fills (q : Assignment) := supply q == some q.result

def FillsSpec (q : Assignment) :=
  Krt q.affix ∧ q.prescribed = none ∧ q.result = .agent

private def maker : Assignment := {affix := .otherKrt 1,result := .agent}

-- coverage: 3.4.67 | exactDefault | Assign agent as the default meaning of a kṛt suffix when its introducing clause leaves the role unspecified.
-- reading: 3.4.67 | exactDefault | Kāśikā treating this as completion of kṛt prescriptions awaiting a meaning, before special role rules. | Affix classification, any direct semantic instruction in the introducing rule, proposed assigned role. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactDefault : RuleExact "3.4.67" fills FillsSpec := by
  refine ⟨?_,⟨maker,by decide⟩,⟨{maker with prescribed := some .action},by decide⟩⟩
  intro q
  cases a : q.affix <;> cases h : q.prescribed <;>
    simp [fills,supply,FillsSpec,Krt,isKrt,a,h,eq_comm (a := Denoted.agent) (b := q.result)]

def passiveRole : Valency → Denoted
  | .objectIntended => .object
  | _ => .action

def Passive (q : Assignment) :=
  (q.valency = .objectIntended ∧ q.result = .object) ∨
    ((q.valency = .objectUnintended ∨ q.valency = .intransitive) ∧ q.result = .action)

theorem passive_iff (q : Assignment) : q.result = passiveRole q.valency ↔ Passive q := by
  cases h : q.valency <;> simp [h,passiveRole,Passive]

def ordinaryRoles (q : Assignment) :=
  [Denoted.agent,passiveRole q.valency].contains q.result

theorem roles_iff (q : Assignment) :
    ordinaryRoles q = true ↔ q.result = .agent ∨ Passive q := by
  simp [ordinaryRoles,passive_iff]

def finite (q : Assignment) :=
  match q.affix with
  | .lakara _ => ordinaryRoles q
  | _ => false

def FiniteSpec (q : Assignment) :=
  (∃ l, q.affix = .lakara l) ∧ (q.result = .agent ∨ Passive q)

private def going : Assignment :=
  {affix := .lakara .lat,result := .object,valency := .objectIntended,motion := true}

-- coverage: 3.4.69 | exactFinite | Assign agent or object to a transitive lakāra and agent or action to an intransitive one.
-- reading: 3.4.69 | exactFinite | Kāśikā taking both occurrences of ca cumulatively and all ten lakāras irrespective of markers. | Affix identity, current use of an object and proposed semantic assignment. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactFinite : RuleExact "3.4.69" finite FiniteSpec := by
  refine ⟨?_,⟨going,by decide⟩,⟨{going with result := .action},by decide⟩⟩
  intro q
  cases h : q.affix <;> simp [finite,FiniteSpec,h,roles_iff]

def exclusive (q : Assignment) :=
  match q.affix with
  | .krtya _ | .kta | .khalSense _ => q.result == passiveRole q.valency
  | _ => false

def ExclusiveSpec (q : Assignment) :=
  (q.affix = .kta ∨ (∃ n, q.affix = .krtya n) ∨ ∃ n, q.affix = .khalSense n) ∧
    Passive q

private def made : Assignment := {going with affix := .kta,root := .krny,motion := false}

-- coverage: 3.4.70 | exactExclusive | Assign only object or action according to current transitivity to kṛtya, kta and khal-meaning suffixes.
-- reading: 3.4.70 | exactExclusive | Kāśikā restricting bhāva to effectively intransitive use, removing default agent before individual exceptions. | Affix designation or khal semantic class, object status in context and proposed assignment. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactExclusive : RuleExact "3.4.70" exclusive ExclusiveSpec := by
  refine ⟨?_,⟨made,by decide⟩,⟨{made with result := .agent},by decide⟩⟩
  intro q
  cases h : q.affix <;> simp [exclusive,ExclusiveSpec,h,passive_iff]

def initial (q : Assignment) :=
  q.affix == .kta && q.focus == .beginning && q.past && ordinaryRoles q

def InitialSpec (q : Assignment) :=
  q.affix = .kta ∧ q.focus = .beginning ∧ q.past = true ∧
    (q.result = .agent ∨ Passive q)

private def started : Assignment :=
  {made with result := .agent,focus := .beginning,past := true}

-- coverage: 3.4.71 | exactInitial | Add agent to the ordinary kta alternatives when the initial stage of an action is construed as past.
-- reading: 3.4.71 | exactInitial | Kāśikā and Padamañjarī on the first moment of an activity. Ca retains object or action as applicable. | Affix identity, focused phase, temporal construal, intended object and assigned role. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/चतुर्थः_पादः
theorem exactInitial : RuleExact "3.4.71" initial InitialSpec := by
  refine ⟨?_,⟨started,by decide⟩,⟨{started with past := false},by decide⟩⟩
  intro q
  simp [initial,InitialSpec,roles_iff,and_assoc]

def listed := [Root.shlish,.shing,.stha,.sit,.vas,.jan,.ruh,.jiryati]
def extended (q : Assignment) :=
  q.motion || q.valency == .intransitive || listed.contains q.root

def Extended (q : Assignment) :=
  q.motion = true ∨ q.valency = .intransitive ∨ q.root = .shlish ∨
  q.root = .shing ∨ q.root = .stha ∨ q.root = .sit ∨ q.root = .vas ∨
  q.root = .jan ∨ q.root = .ruh ∨ q.root = .jiryati

theorem extended_iff (q : Assignment) : extended q = true ↔ Extended q := by
  simp [extended,listed,Extended,or_assoc]

def ktaAgent (q : Assignment) := q.affix == .kta && extended q && ordinaryRoles q

def KtaAgentSpec (q : Assignment) :=
  q.affix = .kta ∧ Extended q ∧ (q.result = .agent ∨ Passive q)

-- coverage: 3.4.72 | exactKtaAgent | Add agent to the kta readings of motion verbs, intransitive roots and śliṣ, śīṅ, sthā, ās, vas, jan, ruh and jīryati.
-- reading: 3.4.72 | exactKtaAgent | Kāśikā root classes with ca retaining ordinary object or action. Object suppression permits bhāva without changing the lexical class. | Root entry, motion and valency analysis, suffix identity and proposed assignment. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactKtaAgent : RuleExact "3.4.72" ktaAgent KtaAgentSpec := by
  refine ⟨?_,⟨{started with root := .shlish,focus := .other},by decide⟩,⟨started,by decide⟩⟩
  intro q
  simp [ktaAgent,KtaAgentSpec,extended_iff,roles_iff,and_assoc]


/-!
The seven kṛtya citations of 68 receive the agent option in addition
to 70. The clause checks the actual stem before inflection as well as
the source root. The Padamañjarī specifically distinguishes gai in
the sense of singing from gāṅ in the sense of motion for geya.
-/
structure Seven where
  q : Assignment
  pre : List String
  stem : String

def citations : List (Root × List String × String) :=
  [(.bhu,[],"bhavya"),(.gai,[],"geya"),(.vac,["pra"],"pravacanīya"),
   (.stha,["upa"],"upasthānīya"),(.jan,[],"janya"),(.plu,["ā"],"āplāvya"),
   (.pat,["ā"],"āpātya")]

def seven (s : Seven) :=
  match s.q.affix with
  | .krtya _ => citations.contains (s.q.root,s.pre,s.stem) && ordinaryRoles s.q
  | _ => false

def SevenSpec (s : Seven) :=
  (∃ id, s.q.affix = .krtya id) ∧
  ((s.q.root = .bhu ∧ s.pre = [] ∧ s.stem = "bhavya") ∨
   (s.q.root = .gai ∧ s.pre = [] ∧ s.stem = "geya") ∨
   (s.q.root = .vac ∧ s.pre = ["pra"] ∧ s.stem = "pravacanīya") ∨
   (s.q.root = .stha ∧ s.pre = ["upa"] ∧ s.stem = "upasthānīya") ∨
   (s.q.root = .jan ∧ s.pre = [] ∧ s.stem = "janya") ∨
   (s.q.root = .plu ∧ s.pre = ["ā"] ∧ s.stem = "āplāvya") ∨
   (s.q.root = .pat ∧ s.pre = ["ā"] ∧ s.stem = "āpātya")) ∧
  (s.q.result = .agent ∨ Passive s.q)

private def geya (r : Root) : Seven :=
  ⟨{affix := .krtya 1,root := r,valency := .objectIntended,result := .agent},[],"geya"⟩

-- coverage: 3.4.68 | exactSeven | Check all seven kṛtya citations with optional agent alongside the ordinary object or action reading.
-- reading: 3.4.68 | exactSeven | Kāśikā and Padamañjarī including the singing root for geya and the inherited 70 alternative. | Kṛtya classification, lexical base, preverbs, intended object, proposed citation stem and role. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/चतुर्थः_पादः
theorem exactSeven : RuleExact "3.4.68" seven SevenSpec := by
  refine ⟨?_,⟨geya .gai,by decide⟩,⟨geya .gang,by decide⟩⟩
  intro s
  cases h : s.q.affix <;> simp [seven,SevenSpec,h,citations,roles_iff]

/- The recipient goghna is an honor-worthy guest, including an
officiant in that position. Eligibility for the offering suffices even
without an actual killing, as explained by the Kāśikā and Padamañjarī. -/
inductive GiftSuffix where | ac | tak | other
  deriving DecidableEq

structure Gift where
  verb : Verb
  upapada : Option String
  guest : Bool := false
  arghaDue : Bool := false
  result : String × GiftSuffix × Denoted

def gifts (g : Gift) : List (String × GiftSuffix × Denoted) :=
  if !g.verb.pre.isEmpty then [] else
  match g.verb.key,g.upapada with
  | .dashGive,none => [("dāśa",.ac,.recipient)]
  | .han,some "go" =>
      if g.guest && g.arghaDue then [("goghna",.tak,.recipient)] else []
  | _,_ => []

def giftTest (g : Gift) := (gifts g).contains g.result

def GiftSpec (g : Gift) :=
  g.verb.pre = [] ∧ g.result.2.2 = .recipient ∧
  ((g.verb.key = .dashGive ∧ g.upapada = none ∧ g.result.1 = "dāśa" ∧
    g.result.2.1 = .ac) ∨
   (g.verb.key = .han ∧ g.upapada = some "go" ∧ g.guest = true ∧
    g.arghaDue = true ∧ g.result.1 = "goghna" ∧ g.result.2.1 = .tak))

private def guest : Gift :=
  {verb := {key := .han},upapada := some "go",guest := true,arghaDue := true,
   result := ("goghna",.tak,.recipient)}

-- coverage: 3.4.73 | exactGift | Check dāśa with ac and goghna with ṭak in the recipient role, restricting the latter to an honor-worthy guest.
-- reading: 3.4.73 | exactGift | Kāśikā on dāśṛ and go plus han, with entitlement to argha sufficient for the guest expression. | Verbal entry and preverbs, companion, guest status and conventional honor, proposed marked citation and meaning. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactGift : RuleExact "3.4.73" giftTest GiftSpec := by
  refine ⟨?_,⟨guest,by decide⟩,⟨{guest with arghaDue := false},by decide⟩⟩
  intro g
  simp only [giftTest,gifts,List.contains_iff_mem]
  split
  · rename_i h
    have ne : g.verb.pre ≠ [] := by simpa using h
    simp [GiftSpec,ne]
  · rename_i h
    have empty : g.verb.pre = [] := by simpa using h
    split
    · rename_i hr hm
      simp [GiftSpec,empty,hr,hm,Prod.ext_iff,and_assoc,and_left_comm,and_comm]
    · rename_i hr hm
      split <;> rename_i he <;>
        simp [GiftSpec,empty,hr,hm,Prod.ext_iff] <;>
        simp_all [and_assoc,and_left_comm,and_comm]
    · rename_i h1 h2
      simp [GiftSpec,empty]
      intro _
      exact ⟨fun hr hn => (h1 hr hn).elim,fun hr hn => (h2 hr hn).elim⟩

/- 75 excludes two of the six kārakas. This is its general distribution,
before the particular apādāna citations of 74. The latter form an
open class in the [Gaṇapāṭha](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/gaNapAThaH/)
at group 44. We make no closed-list claim for that group. -/
def karakas := [Denoted.agent,.object,.instrument,.recipient,.source,.locus]

def unadi (q : Assignment) :=
  match q.affix with
  | .unadi _ => ((karakas.erase .recipient).erase .source).contains q.result
  | _ => false

def UnadiSpec (q : Assignment) :=
  (∃ id, q.affix = .unadi id) ∧
    (q.result = .agent ∨ q.result = .object ∨ q.result = .instrument ∨ q.result = .locus)

private def thread : Assignment := {affix := .unadi 2,result := .object}

-- coverage: 3.4.75 | exactUnadi | Permit uṇādi formations in every kāraka except recipient and source under the general clause.
-- reading: 3.4.75 | exactUnadi | Kāśikā interpreting the dual as both preceding roles, before the named exception of 74. | Supplied uṇādi suffix identity and candidate denotation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactUnadi : RuleExact "3.4.75" unadi UnadiSpec := by
  refine ⟨?_,⟨thread,by decide⟩,⟨{thread with result := .recipient},by decide⟩⟩
  intro q
  have h : (karakas.erase .recipient).erase .source =
      [.agent,.object,.instrument,.locus] := by decide
  cases he : q.affix <;> simp [unadi,UnadiSpec,h,he]

/- 76 contributes the locus. In addition ca preserves a reading
already available from 70, 71 or 72. In particular, ingestion by
itself does not confer agent status. The possession analysis of
bhuktā brāhmaṇāḥ is a separate operation. -/
def locus (q : Assignment) :=
  q.affix == .kta && (q.valency == .intransitive || q.motion || q.ingestion) &&
    (q.result == .locus || exclusive q || initial q || ktaAgent q)

def LocusSpec (q : Assignment) :=
  q.affix = .kta ∧ (q.valency = .intransitive ∨ q.motion = true ∨ q.ingestion = true) ∧
  (q.result = .locus ∨ Passive q ∨
    (q.result = .agent ∧ ((q.focus = .beginning ∧ q.past = true) ∨ Extended q)))

private def meal : Assignment :=
  {affix := .kta,ingestion := true,valency := .objectIntended,result := .locus}

-- coverage: 3.4.76 | exactLocus | Add locus to the kta readings for intransitive, motion or ingestion roots, retaining prior assignments.
-- reading: 3.4.76 | exactLocus | Kāśikā technical dhrauvya and food or drink consumption, with ca retaining 70–72 and no general agent reading for ingestion. | Root classification, valency in use, phase and temporal reference, suffix and assigned role. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactLocus : RuleExact "3.4.76" locus LocusSpec := by
  refine ⟨?_,⟨meal,by decide⟩,⟨{meal with result := .agent},by decide⟩⟩
  intro q
  by_cases ha : q.affix = .kta
  · simp only [locus,LocusSpec,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
      exactExclusive.iff_spec,exactInitial.iff_spec,exactKtaAgent.iff_spec,
      ExclusiveSpec,InitialSpec,KtaAgentSpec,ha]
    by_cases hp : Passive q <;> by_cases hr : q.result = .agent <;>
      simp [hp,hr,or_assoc,and_assoc]
  · simp [locus,LocusSpec,ha]


/-!
## The jus substitution

The ending has its original lakāra, including the four ṅit modes of
3.4.99. The loṭ analogy of 85 never changes this identity. Only a
still pending active third plural jhi can be changed. A successful
query produces the actual preceding text plus the marked ending.
At 110 we show the blocked branch explicitly by keeping jhi, before
the ordinary later changes to jh.

The immediate left unit is supplied by the derivation before this
step. A vikarana between a root and jhi occupies this position itself.
An elided sic retains its grammatical position by pratyayalakṣaṇa.
The exposed stem, in normalized unaccented IAST, can therefore have
a different audible end. The vid entry is that of vetti and dviṣ
is the adādi entry. Abhyasta is the technical designation including
jāgṛ, independent of a string's spelling.

109 checks the additional left contexts alongside the independent
liṅ prescription of 108. It is the general grant before the limitation
at 110. The two school decisions concern jhi still pending after the
obligatory operations. Keeping jhi for the other teachers expresses
the absence of that special substitution at this stage.
-/
inductive Neighbor where
  | sic (status : B063.Sic)
  | abhyasta (identity : Nat)
  | root (r : Root)
  | other (identity : Nat)
  deriving DecidableEq

structure Personal where
  mode : Mode
  current : Option B063.Ending
  left : List Neighbor
  text : List Char
  teacher : B063.Tradition := .others
  result : List Char × B063.Ending

def pending (p : Personal) := p.current == some (.original B063.jhi)
def Pending (p : Personal) :=
  p.current = some (.original ⟨.parasmai,.third,.pl⟩)

def changeTo (p : Personal) (new : B063.Ending) :=
  pending p && p.result == (p.text,new)

def ChangeTo (p : Personal) (new : B063.Ending) :=
  Pending p ∧ p.result.1 = p.text ∧ p.result.2 = new

theorem change_iff (p : Personal) (new : B063.Ending) :
    changeTo p new = true ↔ ChangeTo p new := by
  simp [changeTo,ChangeTo,pending,Pending,B063.jhi,Prod.ext_iff]

def ngit := [Mode.lang,.ling,.lung,.lrng]

def mandatory : Neighbor → Bool
  | .sic _ | .abhyasta _ | .root .vidKnow => true
  | _ => false

def predicts (p : Personal) :=
  ngit.contains p.mode && p.left.getLast?.any mandatory

def Near (p : Personal) (x : Neighbor) := ∃ xs, p.left = xs ++ [x]

def Trigger (p : Personal) :=
  (p.mode = .lang ∨ p.mode = .ling ∨ p.mode = .lung ∨ p.mode = .lrng) ∧
  ((∃ status, Near p (.sic status)) ∨
   (∃ id, Near p (.abhyasta id)) ∨ Near p (.root .vidKnow))

theorem near_iff (p : Personal) (x : Neighbor) :
    p.left.getLast? = some x ↔ Near p x := by
  simp [Near,List.getLast?_eq_some_iff]

theorem predicts_iff (p : Personal) : predicts p = true ↔ Trigger p := by
  simp only [predicts,Trigger,← near_iff,Bool.and_eq_true,List.contains_iff_mem,ngit]
  cases h : p.left.getLast? with
  | none => simp
  | some n =>
    cases n with
    | root r => cases r <;> simp [mandatory]
    | _ => simp [mandatory]

def generalJus (p : Personal) := predicts p && changeTo p .jus
def GeneralSpec (p : Personal) := Trigger p ∧ ChangeTo p .jus

private def jhi : B063.Ending := .original B063.jhi

private def requested (l : Mode) (n : Neighbor) (s : String)
    (endAt : B063.Ending := .jus) : Personal :=
  {mode := l,current := some jhi,left := [n],text := s.toList,result := (s.toList,endAt)}

private def know := requested .lang (.root .vidKnow) "avid"

-- coverage: 3.4.109 | exactGeneralJus | Replace pending ṅit jhi by jus after sic, an abhyasta or immediately preceding vid of vetti.
-- reading: 3.4.109 | exactGeneralJus | Kāśikā carrying ṅit, Padamañjarī on the knowledge root and true lakāra, general prescription before 110. | Original mode, unexpanded ending, ordered neighbors with grammatical histories, stem and proposed ending. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/चतुर्थः_पादः
theorem exactGeneralJus : RuleExact "3.4.109" generalJus GeneralSpec := by
  refine ⟨?_,⟨know,by decide⟩,
    ⟨{know with left := [.root .vidKnow,.other 0]},by decide⟩⟩
  intro p
  simp [generalJus,GeneralSpec,predicts_iff,change_iff]

def endsA (p : Personal) := p.text.getLast? == some 'ā'
def EndsA (p : Personal) := ∃ xs, p.text = xs ++ ['ā']

theorem ends_iff (p : Personal) : endsA p = true ↔ EndsA p := by
  simp [endsA,EndsA,List.getLast?_eq_some_iff]

def restricted (p : Personal) :=
  p.mode == .lung && p.left.getLast? == some (.sic .luk) &&
  changeTo p (if endsA p then .jus else jhi)

def RestrictionSpec (p : Personal) :=
  p.mode = .lung ∧ Near p (.sic .luk) ∧
  ((EndsA p ∧ ChangeTo p .jus) ∨ (¬ EndsA p ∧ ChangeTo p jhi))

private def bhuvan := requested .lung (.sic .luk) "abhū"

-- coverage: 3.4.110 | exactRestriction | After sic-luk replace jhi by jus only when the exposed stem ends in ā and retain jhi otherwise.
-- reading: 3.4.110 | exactRestriction | Kāśikā niyama restricted to elided sic. Audible sic remains under 109 without the ā requirement. | Aorist history, last grammatical unit, exposed stem, pending ending and proposed resulting stem and ending. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactRestriction : RuleExact "3.4.110" restricted RestrictionSpec := by
  refine ⟨?_,⟨requested .lung (.sic .luk) "asthā",by decide⟩,⟨bhuvan,by decide⟩⟩
  intro p
  by_cases ha : EndsA p <;>
    simp [restricted,RestrictionSpec,near_iff,ends_iff,ha,change_iff,and_assoc]

theorem restrictionContrast :
    generalJus bhuvan = true ∧ restricted bhuvan = false ∧
    restricted (requested .lung (.sic .luk) "abhū" jhi) = true ∧
    generalJus (requested .lung (.sic .audible) "akārṣ") = true := by decide

def school (p : Personal) :=
  p.mode == .lang && !predicts p &&
  changeTo p (if p.teacher == .sakatayana then .jus else jhi)

def SchoolSpec (p : Personal) :=
  p.mode = .lang ∧ ¬ Trigger p ∧
  ((p.teacher = .sakatayana ∧ ChangeTo p .jus) ∨
   (p.teacher = .others ∧ ChangeTo p jhi))

theorem school_iff (p : Personal) : school p = true ↔ SchoolSpec p := by
  cases h : p.teacher <;>
    simp only [school,SchoolSpec,h,Bool.and_eq_true,Bool.not_eq_true',
      ← Bool.not_eq_true,predicts_iff] <;> simp [change_iff,and_assoc]

def imperfectA (p : Personal) := endsA p && school p
def ImperfectASpec (p : Personal) := EndsA p ∧ SchoolSpec p

private def yan := requested .lang (.root .other) "ayā" jhi

-- coverage: 3.4.111 | exactImperfectA | At residual genuine laṅ jhi after ā select jus for Śākaṭāyana and leave jhi for the others.
-- reading: 3.4.111 | exactImperfectA | Kāśikā excludes loṭ despite analogy with laṅ. The school option leaves obligatory 109 unaffected. | Original lakāra, teacher, pending ending, neighbor history and exposed stem with proposed output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactImperfectA : RuleExact "3.4.111" imperfectA ImperfectASpec := by
  refine ⟨?_,⟨yan,by decide⟩,⟨{yan with mode := .lot},by decide⟩⟩
  intro p
  simp [imperfectA,ImperfectASpec,school_iff,ends_iff]

def imperfectDvis (p : Personal) :=
  p.left.getLast? == some (.root .dvish) && school p

def ImperfectDvisSpec (p : Personal) := Near p (.root .dvish) ∧ SchoolSpec p

private def hate : Personal :=
  {requested .lang (.root .dvish) "adviṣ" with teacher := .sakatayana}

-- coverage: 3.4.112 | exactImperfectDvis | Apply the Śākaṭāyana jus choice also to genuine laṅ jhi immediately after adādi dviṣ.
-- reading: 3.4.112 | exactImperfectDvis | Kāśikā carrying the teacher and laṅ restrictions, with retention of jhi under the other opinion. | Original mode, ordered neighboring units, current ending, teacher, stem and candidate output. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/चतुर्थः_पादः
theorem exactImperfectDvis : RuleExact "3.4.112" imperfectDvis ImperfectDvisSpec := by
  refine ⟨?_,⟨hate,by decide⟩,⟨{hate with teacher := .others},by decide⟩⟩
  intro p
  simp [imperfectDvis,ImperfectDvisSpec,near_iff,school_iff]


/-!
## Verbal affix designations

The basis of prescription distinguishes the scope of dhātoḥ from
both a nominal affix and an affix prescribed for individually named
roots outside that scope. Padamañjarī at 114 gives jugupsate as a
counterexample. Markers are actual it letters from prior analysis.
A tiṅ address retains its mode and slot even when its visible ending
has changed. The proposed output is the complete list of these two
technical designations at this step, so a simultaneous assignment
fails under the exclusive readings of 115–116.

113 and 114 classify before these two more specific prescriptions.
The later Vedic distribution of 117, including forms showing effects
of both classifications, is outside these certificates.
-/
inductive Basis where | dhatoh | namedRoot | nominal
  deriving DecidableEq

inductive UseOfLing where | blessing | other
  deriving DecidableEq

structure Designation where
  basis : Basis
  personal : Option (Mode × B063.Slot)
  markers : List Char
  use : UseOfLing := .other
  out : List B063.Class

def primary (d : Designation) : Option B063.Class :=
  if d.basis != .dhatoh then none
  else if d.personal.isSome || d.markers.contains 'ś' then some .sarvadhatuka
  else some .ardhadhatuka

def assigns (d : Designation) (cl : B063.Class) :=
  primary d == some cl && d.out == [cl]

def SarvaSpec (d : Designation) :=
  d.basis = .dhatoh ∧ ((∃ m s, d.personal = some (m,s)) ∨ 'ś' ∈ d.markers) ∧
  d.out = [.sarvadhatuka]

private def shap : Designation :=
  {basis := .dhatoh,personal := none,markers := ['ś','p'],out := [.sarvadhatuka]}

-- coverage: 3.4.113 | exactSarva | Designate every tiṅ and śit affix taught under dhātoḥ as sārvadhātuka before the specific overrides.
-- reading: 3.4.113 | exactSarva | Kāśikā and the dhātu scope explained by Bālamanoramā, excluding nominal śas. | Prescribing context, tiṅ mode and slot if any, marker inventory and proposed classification. | https://ashtadhyayi.com/sutraani/3/4/113
theorem exactSarva : RuleExact "3.4.113" (fun d => assigns d .sarvadhatuka) SarvaSpec := by
  refine ⟨?_,⟨shap,by decide⟩,⟨{shap with basis := .nominal,markers := ['ś']},by decide⟩⟩
  intro d
  cases p : d.personal with
  | none =>
    cases h : d.basis <;> simp [assigns,primary,SarvaSpec,h,p] <;> split <;> simp_all
  | some pair =>
    rcases pair with ⟨m,s⟩
    cases h : d.basis <;> simp [assigns,primary,SarvaSpec,h,p]

def RemainderSpec (d : Designation) :=
  d.basis = .dhatoh ∧ d.personal = none ∧ 'ś' ∉ d.markers ∧
    d.out = [.ardhadhatuka]

private def kta : Designation :=
  {basis := .dhatoh,personal := none,markers := ['k'],out := [.ardhadhatuka]}

-- coverage: 3.4.114 | exactRemainder | Designate the remaining affixes prescribed under dhātoḥ as ārdhadhātuka.
-- reading: 3.4.114 | exactRemainder | Kāśikā and Padamañjarī on explicit dhātu prescription excluding mere attachment to a named root, with tiṅ and śit removed. | Basis of the affix rule, personal ending history, marker inventory and classification. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/चतुर्थः_पादः
theorem exactRemainder : RuleExact "3.4.114" (fun d => assigns d .ardhadhatuka) RemainderSpec := by
  refine ⟨?_,⟨kta,by decide⟩,⟨{kta with basis := .namedRoot},by decide⟩⟩
  intro d
  cases h : d.basis <;> cases p : d.personal <;>
    simp [assigns,primary,RemainderSpec,h,p] <;> split <;> simp_all

def overrideAt (m : Mode) (d : Designation) :=
  d.personal.any (fun pair => pair.1 == m) &&
    primary d == some .sarvadhatuka && d.out == [.ardhadhatuka]

def Override (m : Mode) (d : Designation) :=
  d.basis = .dhatoh ∧ (∃ s, d.personal = some (m,s)) ∧ d.out = [.ardhadhatuka]

theorem override_iff (m : Mode) (d : Designation) :
    overrideAt m d = true ↔ Override m d := by
  cases p : d.personal with
  | none => simp [p,overrideAt,Override]
  | some pair =>
    rcases pair with ⟨l,s⟩
    cases h : d.basis <;> simp [overrideAt,Override,p,primary,h]

private def personal (m : Mode) : Designation :=
  {kta with personal := some (m,B063.jhi),markers := []}

-- coverage: 3.4.115 | exactPerfect | Reclassify personal endings of liṭ exclusively as ārdhadhātuka.
-- reading: 3.4.115 | exactPerfect | Kāśikā takes liṭ here as its tiṅ substitute and carries eva to exclude double designation. | Basis, original mode and slot, marker analysis and proposed complete designation list. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactPerfect : RuleExact "3.4.115" (overrideAt .lit) (Override .lit) := by
  refine ⟨override_iff .lit,⟨personal .lit,by decide⟩,
    ⟨{personal .lit with out := [.sarvadhatuka,.ardhadhatuka]},by decide⟩⟩

def benediction (d : Designation) := d.use == .blessing && overrideAt .ling d
def BenedictionSpec (d : Designation) := d.use = .blessing ∧ Override .ling d

-- coverage: 3.4.116 | exactBenediction | Reclassify liṅ personal endings exclusively as ārdhadhātuka when a blessing is expressed.
-- reading: 3.4.116 | exactBenediction | Kāśikā distinguishing āśiṣ from other liṅ readings and maintaining exclusivity. | Prescribing context, mode, slot and use of liṅ, markers and complete classification. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactBenediction : RuleExact "3.4.116" benediction BenedictionSpec := by
  refine ⟨?_,⟨{personal .ling with use := .blessing},by decide⟩,⟨personal .ling,by decide⟩⟩
  intro d
  simp [benediction,BenedictionSpec,override_iff]

end Panini.Certified.Absolutives

