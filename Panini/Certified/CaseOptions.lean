import Panini.RuleExact
import Panini.Certified.Genitives

/-!
# Case choices and their restrictions

A query concerns a particular nominal token, a case *and* a numbered
technical sup ending. CaseAssignment supplies both the generators and
the inverse analysis of endings. Its anabhihita test is used for direct
kārakas. Adnominal and particle associations instead use the actual
dependency, not a test of adjacency. Edges are directed to the dependent
one wishes to mark. Token IDs and the relations holding between them
are input from analysis. Choices are separate possible events, never a
requirement to assign two endings at once.

The default is the Kāśikā's exposition of the numbered rule, before
independent rules of priority and before any separately proposed
vārttika amendment. A blocked query is local to this particular rule.
A successful one does not assert that no exception will intervene.
-/

namespace Panini.Certified.CaseOptions

open Panini.Batch
open B063 (Case Count)
open Panini.Certified.CaseAssignment (Query choices issue Reads Graph linked Related
  Role Argument Slot Expression Unexpressed pending exactScope)

variable {α : Type}

private theorem issue_iff (q : Query α) (ok : Bool) (rows : List Case) :
    issue q ok rows = true ↔ ok = true ∧ ∃ c ∈ rows, Reads q c := by
  cases ok <;> simp [issue, choices, Reads, B063.readSupIff, eq_comm]

private theorem single (q : Query α) (b : Bool) (x : Case) :
    issue q b [x] = true ↔ b = true ∧ Reads q x := by
  simp [issue_iff]

private theorem pair (q : Query α) (b : Bool) (x y : Case) :
    issue q b [x,y] = true ↔ b = true ∧ (Reads q x ∨ Reads q y) := by
  simp [issue_iff]

private theorem findLink (g : Graph α) (test : α → Bool) (p : α → Prop)
    (h : ∀ x, test x = true ↔ p x) : linked g test = true ↔ Related g p := by
  simp [linked, List.mem_map, Related, h]

private def edge (x : α) : Graph α := ⟨2, [(x,2)]⟩

private def arg (r : Role) : Argument := ⟨⟨1,2,r⟩,[]⟩

/-! ## Karmapravacanīya connections

Chapter one supplies the designation for the particle in the current
use. Other uses of the same word are representable. In a two-place
relation the *base* is the measure exceeded, the sovereign, the
principal represented or the earlier gift, respectively. The *other*
is the excess item, domain, representative or repayment. For a rule
allowing the alternative perspectives on lordship we query one
projection at a time. For prati, association includes the relation to
the correlate through the representative or repayment (Kāśikā 2.3.11).
No claim here about the subsequent replacement of an ablative by tasi.
-/

inductive Use where
  | karmapravacaniya | prefixUse | other
  deriving DecidableEq

inductive Particle where
  | apa | ang | pari | prati | adhi | upa | other
  deriving DecidableEq

inductive Relation where
  | excess | dominion | exclusion | representation | requital | other
  deriving DecidableEq

inductive Side where
  | base | other
  deriving DecidableEq

structure Link where
  word : Particle
  usage : Use
  sense : Relation
  side : Side

def kp (l : Link) := l.usage == .karmapravacaniya

def marking (check : Link → Bool) (c : Case) (q : Query (Graph Link)) :=
  issue q (linked q.input (fun l => kp l && check l)) [c]

def Marked (p : Link → Prop) (c : Case) (q : Query (Graph Link)) : Prop :=
  Related q.input (fun l => l.usage = .karmapravacaniya ∧ p l) ∧ Reads q c

private theorem marks (check : Link → Bool) (p : Link → Prop) (c : Case)
    (h : ∀ l, check l = true ↔ p l) (q : Query (Graph Link)) :
    marking check c q = true ↔ Marked p c q := by
  rw [marking,single,Marked]
  apply and_congr_left'
  apply findLink
  intro l
  simp [kp,h]

def particleSpec (q : Query (Graph Link)) :=
  Related q.input (fun l => l.usage = .karmapravacaniya) ∧ Reads q .acc

-- coverage: 2.3.8 | exactParticle | The initial accusative for any token linked to a karmapravacanīya in its current use.
-- reading: 2.3.8 | exactParticle | Kāśikā before the specific overrides of 2.3.9–11. | Technical designation from chapter one, dependency edges and nominal number. | https://sa.wikisource.org/wiki/काशिका/द्वितीयोऽध्यायः/तृतीयः_पादः
theorem exactParticle : RuleExact "2.3.8" (marking (fun _ => true) .acc) particleSpec := by
  constructor
  · intro q
    rw [marking,single,particleSpec]
    apply and_congr_left'
    apply findLink
    intro l
    simp [kp]
  · exact ⟨⟨edge ⟨.other,.karmapravacaniya,.other,.base⟩,.du,.acc,"auṭ"⟩,by decide⟩
  · exact ⟨⟨edge ⟨.other,.prefixUse,.other,.base⟩,.du,.acc,"auṭ"⟩,by decide⟩

def exceedsOrRules (l : Link) :=
  match l.sense with
  | .dominion => true
  | .excess => l.side == Side.base
  | _ => false

def standard (l : Link) :=
  (l.sense = .excess ∧ l.side = .base) ∨
  (l.sense = .dominion ∧ (l.side = .base ∨ l.side = .other))

-- coverage: 2.3.9 | exactStandard | Locative for the standard exceeded or alternatively either pole of lordship under a karmapravacanīya.
-- reading: 2.3.9 | exactStandard | Kāśikā takes sva and svāmin in turn. A query is for one choice of dependent. | Particle designation for this sense and oriented links with their semantic poles. | https://sa.wikisource.org/wiki/काशिका/द्वितीयोऽध्यायः/तृतीयः_पादः
theorem exactStandard : RuleExact "2.3.9" (marking exceedsOrRules .loc) (Marked standard .loc) := by
  constructor
  · apply marks
    intro l
    cases a : l.sense <;> cases b : l.side <;> simp [exceedsOrRules,standard,a,b]
  · exact ⟨⟨edge ⟨.adhi,.karmapravacaniya,.dominion,.other⟩,.sg,.loc,"ṅi"⟩,by decide⟩
  · exact ⟨⟨edge ⟨.upa,.karmapravacaniya,.excess,.other⟩,.sg,.loc,"ṅi"⟩,by decide⟩

def limit (l : Link) :=
  [Particle.apa,.ang].contains l.word || (l.word == .pari && l.sense == .exclusion)

def limitSense (l : Link) :=
  l.word = .apa ∨ l.word = .ang ∨ (l.word = .pari ∧ l.sense = .exclusion)

-- coverage: 2.3.10 | exactLimit | Ablative with karmapravacanīya apa and āṅ and with pari only in exclusion.
-- reading: 2.3.10 | exactLimit | Kāśikā restricts pari by association with apa, excluding for example a mere sign. | Lemma and resolved designation in context, current relation, dependency and number. | https://sa.wikisource.org/wiki/काशिका/द्वितीयोऽध्यायः/तृतीयः_पादः
theorem exactLimit : RuleExact "2.3.10" (marking limit .abl) (Marked limitSense .abl) := by
  constructor
  · apply marks
    intro l
    simp [limit,limitSense,or_assoc]
  · exact ⟨⟨edge ⟨.pari,.karmapravacaniya,.exclusion,.base⟩,.pl,.abl,"bhyas"⟩,by decide⟩
  · exact ⟨⟨edge ⟨.pari,.karmapravacaniya,.other,.base⟩,.pl,.abl,"bhyas"⟩,by decide⟩

def represents (l : Link) :=
  l.side == .base && l.word == .prati && [Relation.representation,.requital].contains l.sense

def original (l : Link) :=
  l.side = .base ∧ l.word = .prati ∧ (l.sense = .representation ∨ l.sense = .requital)

-- coverage: 2.3.11 | exactOriginal | Ablative of the represented original or the earlier gift in the two prati relations.
-- reading: 2.3.11 | exactOriginal | Kāśikā and Nyāsa identify the indirectly linked correlate as the yasmat term. | Oriented semantic links, chapter one particle designation and lexeme, prior to tasi. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.11.htm
theorem exactOriginal : RuleExact "2.3.11" (marking represents .abl) (Marked original .abl) := by
  constructor
  · apply marks
    intro l
    simp [represents,original,and_assoc]
  · exact ⟨⟨edge ⟨.prati,.karmapravacaniya,.requital,.base⟩,.pl,.abl,"bhyas"⟩,by decide⟩
  · exact ⟨⟨edge ⟨.prati,.karmapravacaniya,.requital,.other⟩,.pl,.abl,"bhyas"⟩,by decide⟩


/-! ## Purposive action nouns

The headed stem is the name of the prospective action, not a mere
purpose-bearing agent noun. The oriented input pairs identify actions
undertaken *for* another action, in that order, as at 3.3.10–11.
Bhāva here is the nominal suffix class under bhāve extended in 3.3.11,
not any affix denoting an event (in particular not tumun itself).
-/

inductive Formation where
  | bhavaNominal | agentNoun | infinitive | other
  deriving DecidableEq

structure Goal where
  formation : Formation
  event : Nat
  prospective : Bool
  purposes : List (Nat × Nat)

def goal (q : Query Goal) :=
  let g := q.input
  issue q (g.formation == .bhavaNominal && g.prospective &&
    (g.purposes.map Prod.snd).contains g.event) [.dat]

def goalSpec (q : Query Goal) :=
  q.input.formation = .bhavaNominal ∧ q.input.prospective = true ∧
    (∃ act, (act,q.input.event) ∈ q.input.purposes) ∧ Reads q .dat

-- coverage: 2.3.15 | exactGoal | Dative of a bhāva nominal in the prospective action-for-action sense of tumun.
-- reading: 2.3.15 | exactGoal | Kāśikā and Nyāsa refer to 3.3.11, excluding the agent noun and the ordinary nonpurposive use. | Final suffix family and temporal use with directed purpose edges between actions. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.15.htm
theorem exactGoal : RuleExact "2.3.15" goal goalSpec := by
  constructor
  · intro q
    simp [goal,single,goalSpec,List.mem_map,and_assoc]
  · exact ⟨⟨⟨.bhavaNominal,2,true,[(1,2)]⟩,.sg,.dat,"ṅe"⟩,by decide⟩
  · exact ⟨⟨⟨.agentNoun,2,true,[(1,2)]⟩,.sg,.dat,"ṅe"⟩,by decide⟩

/-! ## Objects of estimation and recognition

The class marker in manya identifies *which root*, not a restriction
to overt śyan in a particular form. The standard signals the contempt,
as opposed to the person being rated (tvā). The literal aprāṇi test
here follows the sūtra as written. Replacing it by a lexical list
(anāvādi) would change, for instance, the outcomes for boat and dog.
-/

inductive Root where
  | manDivadi | manTanadi | jna | other
  deriving DecidableEq

structure Predicate where
  root : Root
  preverbs : List String
  argument : Argument

def object (v : Predicate) :=
  pending v.argument && v.argument.target.role == .object

def Karman (v : Predicate) :=
  Unexpressed v.argument ∧ v.argument.target.role = .object

inductive Judgement where
  | contempt | neutral | praise
  deriving DecidableEq

structure Evaluation where
  verb : Predicate
  value : Judgement
  standardId : Nat
  animate : List Nat

def slight (q : Query Evaluation) :=
  let e := q.input
  let t := e.verb.argument.target.nominal
  issue q (object e.verb && e.verb.root == .manDivadi && e.value == .contempt &&
    t == e.standardId && !e.animate.contains t) [.acc,.dat]

def slightSpec (q : Query Evaluation) :=
  let e := q.input
  Karman e.verb ∧ e.verb.root = .manDivadi ∧ e.value = .contempt ∧
    e.verb.argument.target.nominal = e.standardId ∧
    e.verb.argument.target.nominal ∉ e.animate ∧ (Reads q .acc ∨ Reads q .dat)

private def comparison (r : Root) : Evaluation :=
  ⟨⟨r,[],arg .object⟩,.contempt,2,[3]⟩

-- coverage: 2.3.17 | exactSlight | An unexpressed inanimate standard object with divādi man expressing contempt can be accusative or dative.
-- reading: 2.3.17 | exactSlight | Kāśikā and Nyāsa on the original aprāṇi wording, before its proposed replacement. Bālamanoramā identifies the contempt-indicating object. | Root identity, role occurrence, expression history, standard of comparison, evaluation and animacy. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.17.htm
theorem exactSlight : RuleExact "2.3.17" slight slightSpec := by
  constructor
  · intro q
    simp [slight,object,pair,slightSpec,Karman,exactScope.iff_spec,and_assoc]
  · exact ⟨⟨comparison .manDivadi,.sg,.dat,"ṅe"⟩,by decide⟩
  · exact ⟨⟨comparison .manTanadi,.sg,.dat,"ṅe"⟩,by decide⟩

/-! ## The identifying sign

One edge ends at the nominal used as sign. Its other data tell what
the sign identifies, including the bearer of the attributed condition.
The body-part inventory lists altered parts of *that* bearer. A mere
defect attributed to the eye itself does not put the eye on such a list
for that attribution. A state or kind can be recognized by a sign even
without impairment. The occurrence of an event alone does not suffice.
-/

inductive Observed where
  | bodilyImpairment | kindOrState | event | other
  deriving DecidableEq

structure Evidence where
  observed : Observed
  bearer : Nat
  alteredParts : List (Nat × Nat)
  independent : Bool

def impairment (q : Query (Graph Evidence)) :=
  let t := q.input.target
  issue q (linked q.input fun e => e.independent && e.observed == .bodilyImpairment &&
    e.alteredParts.contains (t,e.bearer)) [.instr]

def impairmentSpec (q : Query (Graph Evidence)) :=
  Related q.input (fun e => e.independent = true ∧ e.observed = .bodilyImpairment ∧
    (q.input.target,e.bearer) ∈ e.alteredParts) ∧ Reads q .instr

-- coverage: 2.3.20 | exactImpairment | Instrumental of an impaired part identifying the impairment of the body to which it belongs.
-- reading: 2.3.20 | exactImpairment | Kāśikā takes aṅga as the body, excluding predication of a defect solely of the part. | Sign links, independent nominal status, affected part-to-body relations and actual bearer of the predication. | https://sa.wikisource.org/wiki/काशिका/द्वितीयोऽध्यायः/तृतीयः_पादः
theorem exactImpairment : RuleExact "2.3.20" impairment impairmentSpec := by
  constructor
  · intro q
    rw [impairment,single,impairmentSpec]
    apply and_congr_left'
    apply findLink
    intro e
    simp [and_assoc]
  · exact ⟨⟨edge ⟨.bodilyImpairment,1,[(2,1)],true⟩,.sg,.instr,"ṭā"⟩,by decide⟩
  · exact ⟨⟨edge ⟨.bodilyImpairment,2,[(2,1)],true⟩,.sg,.instr,"ṭā"⟩,by decide⟩

def indication (q : Query (Graph Evidence)) :=
  issue q (linked q.input fun e => e.independent &&
    [Observed.bodilyImpairment,.kindOrState].contains e.observed) [.instr]

def indicationSpec (q : Query (Graph Evidence)) :=
  Related q.input (fun e => e.independent = true ∧
    (e.observed = .bodilyImpairment ∨ e.observed = .kindOrState)) ∧ Reads q .instr

-- coverage: 2.3.21 | exactIndication | Instrumental for a sign identifying a bearer in an attained state or kind, excluding an embedded sign or mere event marker.
-- reading: 2.3.21 | exactIndication | Kāśikā and Padamañjarī take the sign as independently prominent, outside a subordinating compound. | Sign dependencies and the kind of fact identified, with syntactic independence of the sign. | https://sa.wikisource.org/wiki/काशिका/द्वितीयोऽध्यायः/तृतीयः_पादः
theorem exactIndication : RuleExact "2.3.21" indication indicationSpec := by
  constructor
  · intro q
    rw [indication,single,indicationSpec]
    apply and_congr_left'
    apply findLink
    intro e
    simp
  · exact ⟨⟨edge ⟨.kindOrState,1,[],true⟩,.sg,.instr,"ṭā"⟩,by decide⟩
  · exact ⟨⟨edge ⟨.kindOrState,1,[],false⟩,.sg,.instr,"ṭā"⟩,by decide⟩

/-- The alternatives are the local ones. As the Padamañjarī at
2.3.22 observes, the memory and kṛt genitives have their own priority
in the relevant constructions (2.3.52 and 2.3.65). -/
def recognize (q : Query Predicate) :=
  issue q (object q.input && q.input.root == .jna &&
    q.input.preverbs.contains "sam") [.instr,.acc]

def recognizeSpec (q : Query Predicate) :=
  Karman q.input ∧ q.input.root = .jna ∧ "sam" ∈ q.input.preverbs ∧
    (Reads q .instr ∨ Reads q .acc)

-- coverage: 2.3.22 | exactRecognize | A sam-prefixed jñā with unexpressed object offers instrumental and accusative.
-- reading: 2.3.22 | exactRecognize | Kāśikā on the object prescription before separate genitive overrides. Prefixes are analysed attachments. | Root and all attached preverbs in citation form, object analysis and expression records. | https://sa.wikisource.org/wiki/काशिका/द्वितीयोऽध्यायः/तृतीयः_पादः
theorem exactRecognize : RuleExact "2.3.22" recognize recognizeSpec := by
  constructor
  · intro q
    simp [recognize,object,pair,recognizeSpec,Karman,exactScope.iff_spec,and_assoc]
  · exact ⟨⟨⟨.jna,["sam"],arg .object⟩,.du,.instr,"bhyām"⟩,by decide⟩
  · exact ⟨⟨⟨.jna,["pra"],arg .object⟩,.du,.instr,"bhyām"⟩,by decide⟩


/-! ## Ordinary cause versus instrument and purpose

The semantic analysis lists the factors capable of producing a result
and the relation actually conveyed. The ability alone is insufficient
when the speaker presents, for example, the purpose instead. A cause
need not play an active role in an operation. The agent set includes
instigators bearing kartṛ by 1.4.55. See Padamañjarī 2.3.23–25.
-/

inductive Construal where
  | causation | purpose | instrument | other
  deriving DecidableEq

inductive Kind where
  | debt | quality | other
  deriving DecidableEq

inductive Gender where
  | masculine | feminine | neuter
  deriving DecidableEq

structure Factor where
  nominal : Nat
  productive : List Nat
  relation : Construal
  kind : Kind
  agents : List Nat
  gender : Gender

def cause (f : Factor) :=
  f.productive.contains f.nominal && f.relation == .causation

def Cause (f : Factor) := f.nominal ∈ f.productive ∧ f.relation = .causation

private theorem cause_iff (f : Factor) : cause f = true ↔ Cause f := by
  simp [cause,Cause]

def causal (q : Query Factor) := issue q (cause q.input) [.instr]

def causalSpec (q : Query Factor) := Cause q.input ∧ Reads q .instr

private def reason (k : Kind) : Factor := ⟨2,[2],.causation,k,[],.neuter⟩

-- coverage: 2.3.23 | exactCausal | Instrumental of a factor presented as a cause capable of bringing about the result.
-- reading: 2.3.23 | exactCausal | Padamañjarī distinguishes ordinary cause from a technical instigator and from an intended purpose, before exceptions. | Semantic potential of the factors in this result and the relation actually expressed. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/द्वितीयोऽध्यायः/तृतीयः_पादः
theorem exactCausal : RuleExact "2.3.23" causal causalSpec := by
  constructor
  · intro q
    rw [causal,single,cause_iff,causalSpec]
  · exact ⟨⟨reason .other,.sg,.instr,"ṭā"⟩,by decide⟩
  · exact ⟨⟨{reason .other with relation := .purpose},.sg,.instr,"ṭā"⟩,by decide⟩

def debt (q : Query Factor) :=
  let f := q.input
  issue q (cause f && f.kind == .debt && !f.agents.contains f.nominal) [.abl]

def debtSpec (q : Query Factor) :=
  Cause q.input ∧ q.input.kind = .debt ∧ q.input.nominal ∉ q.input.agents ∧ Reads q .abl

-- coverage: 2.3.24 | exactDebt | Ablative of a debt construed as cause unless it has agent status.
-- reading: 2.3.24 | exactDebt | Kāśikā carries hetau and excludes even the instigating kartṛ. | Intended cause relation, debt denotation, agents of this event including the prayojaka. | https://sa.wikisource.org/wiki/काशिका/द्वितीयोऽध्यायः/तृतीयः_पादः
theorem exactDebt : RuleExact "2.3.24" debt debtSpec := by
  constructor
  · intro q
    simp [debt,single,cause_iff,debtSpec,and_assoc]
  · exact ⟨⟨reason .debt,.sg,.abl,"ṅasi"⟩,by decide⟩
  · exact ⟨⟨{reason .debt with agents := [2]},.sg,.abl,"ṅasi"⟩,by decide⟩

def quality (q : Query Factor) :=
  let f := q.input
  issue q (cause f && f.kind == .quality && f.gender != .feminine) [.abl,.instr]

def qualitySpec (q : Query Factor) :=
  Cause q.input ∧ q.input.kind = .quality ∧
    (q.input.gender = .masculine ∨ q.input.gender = .neuter) ∧
    (Reads q .abl ∨ Reads q .instr)

-- coverage: 2.3.25 | exactQuality | A quality as cause in masculine or neuter permits both ablative and instrumental.
-- reading: 2.3.25 | exactQuality | Kāśikā, undivided sūtra, with guṇa in the strict quality sense also reported first by the Padamañjarī. | Current cause relation and potential, denotation and grammatical gender. | https://sa.wikisource.org/wiki/काशिका/द्वितीयोऽध्यायः/तृतीयः_पादः
theorem exactQuality : RuleExact "2.3.25" quality qualitySpec := by
  constructor
  · intro q
    cases h : q.input.gender <;> simp [quality,pair,cause_iff,qualitySpec,h,and_assoc]
  · exact ⟨⟨reason .quality,.sg,.abl,"ṅasi"⟩,by decide⟩
  · exact ⟨⟨{reason .quality with gender := .feminine},.sg,.abl,"ṅasi"⟩,by decide⟩

/-! ### The overt word hetu

The focus and the accompanying word are queried together. Their input
numbers are grammatically resolved. The executable tests whether a
common assignment to both is possible. A heterogeneous pair cannot
pass merely because each form is acceptable separately. This follows
Nyāsa on the literal word and its apposition, and Padamañjarī on
sarvanāmnaḥ as genitive. The distinct supplementary proposal about the
usual distribution of *all* cases with synonyms is not the rule here.
-/

structure Apposition where
  factor : Query Factor
  companion : Query String
  -- Token IDs in apposition to this occurrence of the companion.
  associates : List Nat
  -- Bearers of the technical sarvanāman designation.
  pronouns : List Nat

def overt (a : Apposition) :=
  let f := a.factor.input
  cause f && a.companion.input == "hetu" && a.associates.contains f.nominal

def Overt (a : Apposition) :=
  Cause a.factor.input ∧ a.companion.input = "hetu" ∧
    a.factor.input.nominal ∈ a.associates

def both (a : Apposition) (rows : List Case) :=
  rows.any fun c => issue a.factor true [c] && issue a.companion true [c]

def Together (a : Apposition) (c : Case) :=
  Reads a.factor c ∧ Reads a.companion c

def explicitCause (a : Apposition) := overt a && both a [.gen]

def explicitSpec (a : Apposition) := Overt a ∧ Together a .gen

private def genHetu : Apposition :=
  ⟨⟨reason .other,.sg,.gen,"ṅas"⟩,⟨"hetu",.sg,.gen,"ṅas"⟩,[2],[]⟩

-- coverage: 2.3.26 | exactOvert | Genitive assignment to the causal expression and apposed hetu in the same dependency.
-- reading: 2.3.26 | exactOvert | Nyāsa on literal hetu and samānādhikaraṇya before the pronominal alternative and synonym extensions. | Causal semantics, companion lemma, apposition and each nominal's grammatical number. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.26.htm
theorem exactOvert : RuleExact "2.3.26" explicitCause explicitSpec := by
  constructor
  · intro a
    simp [explicitCause,overt,cause_iff,both,single,explicitSpec,Overt,Together,and_assoc]
  · exact ⟨genHetu,by decide⟩
  · exact ⟨{genHetu with associates := [3]},by decide⟩

def pronominal (a : Apposition) :=
  overt a && a.pronouns.contains a.factor.input.nominal && both a [.instr,.gen]

def pronominalSpec (a : Apposition) :=
  Overt a ∧ a.factor.input.nominal ∈ a.pronouns ∧
    (Together a .instr ∨ Together a .gen)

-- coverage: 2.3.27 | exactPronominal | With a sarvanāman conveying cause and the word hetu, admit a matched instrumental or genitive pair.
-- reading: 2.3.27 | exactPronominal | Padamañjarī on the sūtra proper takes the two words together, before the separate proposal for nimitta and others. | Causal apposition and lemma, sarvanāman status, resolved numbers of both terms. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/द्वितीयोऽध्यायः/तृतीयः_पादः
theorem exactPronominal : RuleExact "2.3.27" pronominal pronominalSpec := by
  constructor
  · intro a
    simp [pronominal,overt,cause_iff,both,single,pronominalSpec,Overt,Together,and_assoc]
  · exact ⟨{genHetu with pronouns := [2], factor := ⟨reason .other,.sg,.instr,"ṭā"⟩, companion := ⟨"hetu",.sg,.instr,"ṭā"⟩},by decide⟩
  · exact ⟨{genHetu with pronouns := [2], factor := ⟨reason .other,.sg,.instr,"ṭā"⟩},
            by decide⟩


/-! ## Direction and distance

Links point to the reference term, *not* to the word expressing
distance (contrast 2.3.35). Senses are current denotations. 'Difference'
includes synonymous expressions of otherness, not mere negation.
'Counterpart' identifies the second term of an already introduced pair.
The etymology of a directional term is not sufficient if the current
meaning is a part, as in 'the front part of the body'.

For the priority between the two directional rules, 2.3.29 first
supplies a general ablative, including directional añc compounds.
The more specific genitive requires an audible suffix, so it does not
arise for the luk of 5.3.30. The expressly mentioned āc and āhi are
also reserved to 2.3.29. For enap compare CaseAssignment.exactEnap.
-/

open Panini.Certified.CaseAssignment (Scale)

inductive Domain where
  | direction | place | time | part | other
  deriving DecidableEq

inductive Meaning where
  | difference | counterpart | exclusion | other
  deriving DecidableEq

inductive Ending where
  | ac | ahi | other
  deriving DecidableEq

structure Word where
  lemma : String
  meaning : Meaning := .other
  scale : Scale := .other
  directionalLexeme : Bool := false
  domain : Domain := .other
  -- Final derivational affix, if any. Its semantic domain is recorded
  -- separately, since an affix on a direction word may have other force.
  ending : Option Ending := none
  affixSense : Domain := .other
  elided : Bool := false

def ddk (d : Domain) := [Domain.direction,.place,.time].contains d

def DDK (d : Domain) := d = .direction ∨ d = .place ∨ d = .time

def reserved (w : Word) :=
  !w.elided && [some Ending.ac,some Ending.ahi].contains w.ending

def farOrNear (w : Word) := w.scale != .other

def FarOrNear (w : Word) := w.scale = .far ∨ w.scale = .near

private theorem scale_iff (w : Word) : farOrNear w = true ↔ FarOrNear w := by
  cases h : w.scale <;> simp [farOrNear,FarOrNear,h]

def apart (w : Word) :=
  w.meaning == .difference || (w.lemma == "ārāt" && farOrNear w) ||
    (w.lemma == "itara" && w.meaning == .counterpart) ||
    (w.lemma == "ṛte" && w.meaning == .exclusion) ||
    (w.directionalLexeme && ddk w.domain) || reserved w

def Apart (w : Word) :=
  w.meaning = .difference ∨ (w.lemma = "ārāt" ∧ FarOrNear w) ∨
    (w.lemma = "itara" ∧ w.meaning = .counterpart) ∨
    (w.lemma = "ṛte" ∧ w.meaning = .exclusion) ∨
    (w.directionalLexeme = true ∧ DDK w.domain) ∨
    (w.elided = false ∧ (w.ending = some .ac ∨ w.ending = some .ahi))

def reference (q : Query (Graph Word)) := issue q (linked q.input apart) [.abl]

def referenceSpec (q : Query (Graph Word)) := Related q.input Apart ∧ Reads q .abl

private def prior (d : Domain) : Word :=
  {lemma := "pūrva", directionalLexeme := true, domain := d}

-- coverage: 2.3.29 | exactReference | Ablative reference term with otherness including itara, ārāt, exclusive ṛte, direction words including directional añc compounds, āc or āhi.
-- reading: 2.3.29 | exactReference | Kāśikā with Padamañjarī on space, time and direction but not part or nondirectional añc. Initial assignment before 2.3.30. | Normalized lexical identities and senses, directional class of the whole term, technical final affix and reference edges. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/द्वितीयोऽध्यायः/तृतीयः_पादः
theorem exactReference : RuleExact "2.3.29" reference referenceSpec := by
  constructor
  · intro q
    rw [reference,single,referenceSpec]
    apply and_congr_left'
    apply findLink
    intro w
    simp [apart,Apart,scale_iff,ddk,DDK,reserved,or_assoc]
  · exact ⟨⟨edge (prior .time),.sg,.abl,"ṅasi"⟩,by decide⟩
  · exact ⟨⟨edge (prior .part),.sg,.abl,"ṅasi"⟩,by decide⟩

def directionalSuffix (w : Word) :=
  w.ending.isSome && !w.elided && ddk w.affixSense && !reserved w

def directional (q : Query (Graph Word)) :=
  issue q (linked q.input directionalSuffix) [.gen]

def directionalSpec (q : Query (Graph Word)) :=
  Related q.input (fun w => w.ending = some .other ∧ w.elided = false ∧
    DDK w.affixSense) ∧ Reads q .gen

private def south (s : Ending) : Word :=
  {lemma := "dakṣiṇa", directionalLexeme := true, domain := .place,
    ending := some s, affixSense := .place}

-- coverage: 2.3.30 | exactDirectional | The reference term takes genitive with a pronounced affix having the directional, spatial or temporal force of atasuc except āc and āhi.
-- reading: 2.3.30 | exactDirectional | Bālamanoramā on the sense of atasuc and Kaiyaṭa's audible-suffix interpretation reported by Tattvabodhinī. Explicit reservations of 2.3.29 take priority. | Affix identity and denotation as in 5.3.27 onwards, lopa status, dependency and number. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.30.htm
theorem exactDirectional : RuleExact "2.3.30" directional directionalSpec := by
  constructor
  · intro q
    rw [directional,single,directionalSpec]
    apply and_congr_left'
    apply findLink
    intro w
    cases h : w.ending with
    | none => simp [directionalSuffix,h]
    | some e =>
      cases e <;> cases b : w.elided <;> simp [directionalSuffix,h,b,reserved,ddk,DDK]
  · exact ⟨⟨edge (south .other),.sg,.gen,"ṅas"⟩,by decide⟩
  · exact ⟨⟨edge (south .ahi),.sg,.gen,"ṅas"⟩,by decide⟩

def distance (q : Query (Graph Word)) :=
  issue q (linked q.input (fun w => farOrNear w && w.lemma != "ārāt")) [.gen,.abl]

def distanceSpec (q : Query (Graph Word)) :=
  Related q.input (fun w => FarOrNear w ∧ w.lemma ≠ "ārāt") ∧
    (Reads q .gen ∨ Reads q .abl)

-- coverage: 2.3.34 | exactDistance | Genitive or ablative of the reference term of words denoting near or far, reserving ārāt to 2.3.29.
-- reading: 2.3.34 | exactDistance | Kāśikā on 2.3.34 with the specific treatment of ārāt at 2.3.29, including all synonyms. | Dependency graph directed to the reference terms, lemma and distance meaning of each governor. | https://sa.wikisource.org/wiki/काशिका/द्वितीयोऽध्यायः/तृतीयः_पादः
theorem exactDistance : RuleExact "2.3.34" distance distanceSpec := by
  constructor
  · intro q
    rw [distance,pair,distanceSpec]
    apply and_congr_left'
    apply findLink
    intro w
    simp [scale_iff]
  · exact ⟨⟨edge {lemma := "abhyāśa",scale := .near},.sg,.gen,"ṅas"⟩,by decide⟩
  · exact ⟨⟨edge {lemma := "ārāt",scale := .near},.sg,.gen,"ṅas"⟩,by decide⟩


/-! ## What the nominal itself must communicate

Content is evaluated after previous expression, not by collecting
every role the referent in fact plays. For example, a predicate can
already express the agent. The list records all additional demands
on this nominal, not information supplied by sentence context.
It may be empty even for an analysed prātipadika (a meaningless
nipāta). Number is resolved upstream, including for numerals.
-/

inductive Content where
  | stem | gender | measure | number
  | address | direct (role : Role) | connection | other
  deriving DecidableEq

def plain (q : Query (List Content)) :=
  issue q (q.input.all fun x =>
    [Content.stem,.gender,.measure,.number].contains x) [.nom]

def plainSpec (q : Query (List Content)) :=
  (∀ x ∈ q.input, x = .stem ∨ x = .gender ∨ x = .measure ∨ x = .number) ∧
    Reads q .nom

-- coverage: 2.3.46 | exactPlain | First case when nothing beyond stem content, gender, measure or number needs expression, including semantically empty nipātas.
-- reading: 2.3.46 | exactPlain | Kāśikā with the broader prātipadikārtha reading reported by Padamañjarī. Number can already be lexical. Address is a separate prescription. | Prātipadika status is presupposed. Input is the exhaustive nominal content still in view after prior expression, and resolved number. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/द्वितीयोऽध्यायः/तृतीयः_पादः
theorem exactPlain : RuleExact "2.3.46" plain plainSpec := by
  constructor
  · intro q
    simp [plain,single,plainSpec]
  · exact ⟨⟨[.stem,.gender,.number],.du,.nom,"au"⟩,by decide⟩
  · exact ⟨⟨[.stem,.gender,.number,.direct .object],.du,.nom,"au"⟩,by decide⟩

/-! A dependency records the current construal rather than a possible
historical origin of the relationship in a kāraka interaction. The link
can involve an action and need not be one of the example relations of
ownership, kinship or whole and part. It is directional. In "the king's
man's house" the man is the head of one dependency, subordinate in the
other. Only the end at which connection itself is expressed receives
the genitive. Separate upapada prescriptions can override this default.
-/

structure Dependency (α : Type) where
  head : α
  -- Word-level content of the dependent relative to this head.
  demands : List Content

def relational (d : Dependency α) :=
  d.demands.contains .connection && d.demands.all fun x =>
    [Content.stem,.gender,.measure,.number,.connection].contains x

def Relational (d : Dependency α) :=
  Content.connection ∈ d.demands ∧
    (∀ x ∈ d.demands, x = .stem ∨ x = .gender ∨ x = .measure ∨
      x = .number ∨ x = .connection)

private theorem relational_iff (d : Dependency α) : relational d = true ↔ Relational d := by
  simp [relational,Relational]

def residue (q : Query (Graph (Dependency Nat))) :=
  issue q (linked q.input relational) [.gen]

def residueSpec (q : Query (Graph (Dependency Nat))) :=
  Related q.input Relational ∧ Reads q .gen

-- coverage: 2.3.50 | exactResidue | The default genitive marks the subordinate expressing a connection beyond nominal content without an added direct kāraka or other demand.
-- reading: 2.3.50 | exactResidue | Padamañjarī on śeṣa and on why the head of the same connection does not take this genitive. Before specific restrictions. | Directed dependencies and the meanings presented at word level, distinct from the underlying participants or sentence-level implications. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/द्वितीयोऽध्यायः/तृतीयः_पादः
theorem exactResidue : RuleExact "2.3.50" residue residueSpec := by
  constructor
  · intro q
    rw [residue,single,residueSpec,findLink _ _ _ relational_iff]
  · exact ⟨⟨⟨2,[(⟨3,[.connection]⟩,2),(⟨2,[.connection]⟩,1)]⟩,.sg,.gen,"ṅas"⟩,
            by decide⟩
  · exact ⟨⟨⟨3,[(⟨3,[.connection]⟩,2),(⟨2,[.connection]⟩,1)]⟩,.sg,.gen,"ṅas"⟩,
            by decide⟩

/-! ## Direction to offer

Nyāsa on 2.3.61 identifies edible oblation as opposed to any ritual
material. The restriction concerning prasthita is lexical modification
of the offering, not simply a state of affairs. It is accounted for as
vyavasthitavibhāṣā there. The rule is not confined to Vedic texts. The
root brū includes anubrūhi. With divādi iṣ the actual preṣya imperative
is specified. This is a direct object, not a śeṣa construction.
-/

inductive OrderRoot where
  | isDivadi | bru | other
  deriving DecidableEq

structure Order where
  root : OrderRoot
  preverbs : List String
  lakara : String
  person : String
  count : Count
  argument : Argument
  -- Each recipient entry belongs to the same predicate as the argument.
  participants : List (Role × Nat)
  deities : List Nat
  foodOfferings : List Nat
  -- Attributive lemma, token it modifies.
  modifiers : List (String × Nat)

def orderForm (v : Order) :=
  (v.root == .bru || (v.root == .isDivadi && v.preverbs == ["pra"])) &&
    (v.lakara,v.person,v.count) == ("loṭ","madhyama",Count.sg)

def oblation (q : Query Order) :=
  let o := q.input
  let t := o.argument.target
  issue q (orderForm o && pending o.argument && t.role == .object &&
    o.foodOfferings.contains t.nominal &&
    !o.modifiers.contains ("prasthita",t.nominal) &&
    o.deities.any fun d => o.participants.contains (.recipient,d)) [.gen]

def oblationSpec (q : Query Order) :=
  let o := q.input
  let t := o.argument.target
  (o.root = .bru ∨ (o.root = .isDivadi ∧ o.preverbs = ["pra"])) ∧
    o.lakara = "loṭ" ∧ o.person = "madhyama" ∧ o.count = .sg ∧
    Unexpressed o.argument ∧ t.role = .object ∧ t.nominal ∈ o.foodOfferings ∧
    ("prasthita",t.nominal) ∉ o.modifiers ∧
    (∃ d ∈ o.deities, (Role.recipient,d) ∈ o.participants) ∧ Reads q .gen

private def command : Order :=
  ⟨.bru,["anu"],"loṭ","madhyama",.sg,arg .object,[(.recipient,3)],[3],[2],[]⟩

-- coverage: 2.3.61 | exactOblation | Genitive of the edible offering object with preṣya or brū in second singular imperative, deity as recipient and no prasthita modifier.
-- reading: 2.3.61 | exactOblation | Nyāsa includes both registers, identifies edible havis and derives the lexical prasthita exclusion by restricted distribution. | Verb analysis, unexpressed object, co-participants, token classifications and modifier edges of this event. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.61.htm
theorem exactOblation : RuleExact "2.3.61" oblation oblationSpec := by
  constructor
  · intro q
    simp [oblation,orderForm,single,oblationSpec,exactScope.iff_spec,and_assoc]
  · exact ⟨⟨command,.sg,.gen,"ṅas"⟩,by decide⟩
  · exact ⟨⟨{command with modifiers := [("prasthita",2)]},.sg,.gen,"ṅas"⟩,by decide⟩


/-! ## Restrictions on the genitive proposed by 2.3.65

These inputs concern a kṛt head. Technical identity and current
shape after marker removal are distinct. In particular u includes
bare u and u-final suffixes such as iṣṇuc. The l uses include
substitutes (including śatṛ and śānac, kānac and kvasu) and ki and
kin treated like liṭ. Non-substituting śatṛ is grouped with śānan,
cānaś and tṛn by the span of 3.2.124–135. Khal meaning is the
difficulty or ease of 3.3.126, including yuc there. The input uses
normalized phonemes, with short u distinguished from ū.

This is the Nyāsa reading with the qualifications reported by the
Kāśikā. An audit asks whether a proposed genitive can be cancelled
or kept *at this rule*. Removal concerns only the kāraka genitive
of 2.3.65, never an independently justified śeṣa or 2.3.67–68 use.
-/

open Panini.Certified.CaseAssignment (Register)

inductive Affix where
  | ki | kin | ukan | tosun | kasun | kta | ktavatu
  | sanan | canas | satr | trn | krtya | other
  deriving DecidableEq

structure Head where
  affix : Affix
  -- The effective kṛt suffix's sounds in reverse order, before sandhi.
  reversed : List Char
  root : String
  register : Register := .speech
  substitutesFor : Option String := none -- lakāra replaced
  indeclinable : Bool := false
  easeOrDifficulty : Bool := false
  -- Amitra sense of dviṣ in the independent śatṛ prescription 3.2.131.
  enemy : Bool := false

structure Governed where
  head : Head
  argument : Argument
  others : List Slot := []

def participant (g : Governed) :=
  pending g.argument && [Role.agent,.object].contains g.argument.target.role

def Participant (g : Governed) : Prop :=
  Unexpressed g.argument ∧
    (g.argument.target.role = .agent ∨ g.argument.target.role = .object)

private theorem participant_iff (g : Governed) : participant g = true ↔ Participant g := by
  simp [participant,Participant,exactScope.iff_spec]

/-- Forgetting the extra details on a kṛt head recovers exactly the
candidate tested at 2.3.65, independently of the coarser classification
of that head. Thus the audit works on precisely the proposed endings. -/
theorem sameProposal (q : Query Governed) (k : Genitives.Krt) :
    issue q (participant q.input) [.gen] =
      Genitives.krt ⟨⟨some k,q.input.argument,q.input.others⟩,q.number,q.row,q.affix⟩ := by
  simp [Genitives.krt,Genitives.available,participant,issue]

def prohibited (h : Head) :=
  h.substitutesFor.isSome || [Affix.ki,.kin].contains h.affix ||
  h.reversed.head? == some 'u' ||
  (h.affix == .ukan && !(h.root == "kam" && h.register == .speech)) ||
  (h.indeclinable && ![Affix.tosun,.kasun].contains h.affix) ||
  [Affix.kta,.ktavatu].contains h.affix || h.easeOrDifficulty ||
  [Affix.sanan,.canas,.satr,.trn].contains h.affix

def Prohibited (h : Head) :=
  (∃ l, h.substitutesFor = some l) ∨ h.affix = .ki ∨ h.affix = .kin ∨
  (∃ rest, h.reversed = 'u' :: rest) ∨
  (h.affix = .ukan ∧ (h.root ≠ "kam" ∨ h.register ≠ .speech)) ∨
  (h.indeclinable = true ∧ h.affix ≠ .tosun ∧ h.affix ≠ .kasun) ∨
  h.affix = .kta ∨ h.affix = .ktavatu ∨ h.easeOrDifficulty = true ∨
  h.affix = .sanan ∨ h.affix = .canas ∨ h.affix = .satr ∨ h.affix = .trn

private theorem prohibited_iff (h : Head) : prohibited h = true ↔ Prohibited h := by
  cases a : h.reversed <;>
    simp [prohibited,Prohibited,Option.isSome_iff_exists,a,or_assoc,not_or]

def varies (h : Head) :=
  h.affix == .satr && h.substitutesFor.isNone && h.root == "dviṣ" && h.enemy

def Varies (h : Head) :=
  h.affix = .satr ∧ h.substitutesFor = none ∧ h.root = "dviṣ" ∧ h.enemy = true

inductive Action where
  | cancel | keep
  deriving DecidableEq

def review (q : Query Governed) : List Action :=
  let h := q.input.head
  if !issue q (participant q.input) [.gen] then []
  else if prohibited h then
    if varies h then [.cancel,.keep] else [.cancel]
  else [.keep]

def audit (x : Query Governed × Action) := (review x.1).contains x.2

def auditSpec (x : Query Governed × Action) :=
  (Participant x.1.input ∧ Reads x.1 .gen) ∧
    match x.2 with
    | .cancel => Prohibited x.1.input.head
    | .keep => ¬Prohibited x.1.input.head ∨ Varies x.1.input.head

private def auditTrial (h : Head) : Query Governed :=
  ⟨{head := h,argument := arg .object},.sg,.gen,"ṅas"⟩

-- coverage: 2.3.69 | exactAudit | Cancel the 2.3.65 genitive for l, u-final, uka, indeclinable, niṣṭhā, khal-meaning and tṛn-group derivatives with the attested exclusions and option.
-- reading: 2.3.69 | exactAudit | Kāśikā and Nyāsa including ki and kin, speech kam with ukañ exempt, tosun and kasun exempt, optional ban for the śatṛ of 3.2.131. | Technical kṛt analysis with sounds, derivational source, lexical root, sense, register and argument expression records. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.69.htm
theorem exactAudit : RuleExact "2.3.69" audit auditSpec := by
  constructor
  · rintro ⟨q,a⟩
    have v : varies q.input.head = true ↔ Varies q.input.head := by
      simp [varies,Varies,and_assoc]
    have i := single q (participant q.input) .gen
    rw [participant_iff] at i
    simp only [audit,review,auditSpec,← i,← prohibited_iff,← v]
    cases a <;> cases issue q (participant q.input) [.gen] <;>
      cases prohibited q.input.head <;> cases varies q.input.head <;> decide
  · exact ⟨(auditTrial {affix := .other,reversed := ['u','ṇ','ṣ','i'],root := "kṛ"},
           .cancel),by decide⟩
  · exact ⟨(auditTrial {affix := .ukan,reversed := ['a','k','u'],root := "kam"},
           .cancel),by decide⟩

/-! ### Kṛtya

Use the Padamañjarī's division of 2.3.71. If both kinds of participant
have a claim on the same derivative, neither gets this genitive.
Otherwise only the agent can vary between genitive and instrumental.
The object genitive, e.g. with agentive geya, does not vary. We test
survival of these genitives and the agent alternative. The choice of
a replacement case for an excluded object is left to its own rules.
-/

def opposed (g : Governed) :=
  let t := g.argument.target
  g.others.any fun s =>
    s.predicate == t.predicate && pending ⟨s,g.argument.marks⟩ &&
    [(Role.agent,Role.object),(.object,.agent)].contains (t.role,s.role)

def Opposed (g : Governed) :=
  let t := g.argument.target
  ∃ s ∈ g.others, s.predicate = t.predicate ∧
    Unexpressed ⟨s,g.argument.marks⟩ ∧
    ((t.role = .agent ∧ s.role = .object) ∨ (t.role = .object ∧ s.role = .agent))

def agentChoice (q : Query Governed) :=
  let g := q.input
  let applies := g.head.affix == .krtya && participant g
  issue q applies ((if opposed g then [] else [Case.gen]) ++
    (if g.argument.target.role == .agent then [.instr] else []))

def agentSpec (q : Query Governed) :=
  let g := q.input
  g.head.affix = .krtya ∧ Participant g ∧
    ((¬Opposed g ∧ Reads q .gen) ∨
      (g.argument.target.role = .agent ∧ Reads q .instr))

private def gerundive : Governed :=
  {head := {affix := .krtya, reversed := ['a','y','v','a','t'],root := "nī"},
   argument := arg .agent}

-- coverage: 2.3.71 | exactAgentChoice | In kṛtya dependencies only the agent gains an instrumental alternative. Neither genitive survives simultaneous entitlement.
-- reading: 2.3.71 | exactAgentChoice | Padamañjarī divides the rule to incorporate the ubhayaprāpti restriction. Other object cases are separate prescriptions. | Technical kṛtya class, all coarguments indexed to their predicates, roles and prior expression channels. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/द्वितीयोऽध्यायः/तृतीयः_पादः
theorem exactAgentChoice : RuleExact "2.3.71" agentChoice agentSpec := by
  constructor
  · intro q
    have o : opposed q.input = true ↔ Opposed q.input := by
      simp [opposed,Opposed,exactScope.iff_spec,and_assoc]
    simp only [agentChoice,issue_iff,agentSpec,← o,Bool.and_eq_true,beq_iff_eq,participant_iff]
    by_cases a : q.input.argument.target.role = .agent <;>
      cases opposed q.input <;> simp [a,and_assoc]
  · exact ⟨⟨gerundive,.sg,.instr,"ṭā"⟩,by decide⟩
  · exact ⟨⟨{gerundive with others := [⟨1,3,.object⟩]},.sg,.gen,"ṅas"⟩,by decide⟩


/-! ## Two choices in the relational domain

Only similarity denoted independently by the word is relevant.
A particle like iva can suggest a likeness in context. It is not
itself such a word. The standard is a relational dependent, as opposed
to a quality serving as the reason or instrument of comparison.
The two lexical exceptions keep the ordinary genitive from 2.3.50.
-/

inductive Comparison where
  | denotesLikeness | indicatesLikeness | other
  deriving DecidableEq

structure CompareWord where
  lemma : String
  force : Comparison

def compareRows (d : Dependency CompareWord) : List Case :=
  if relational d && d.head.force == .denotesLikeness then
    if ["tulā","upamā"].contains d.head.lemma then [.gen] else [.instr,.gen]
  else []

def compareCase (q : Query (Graph (Dependency CompareWord))) :=
  linked q.input (fun d => issue q true (compareRows d))

def compareSpec (q : Query (Graph (Dependency CompareWord))) :=
  Related q.input fun d =>
    Relational d ∧ d.head.force = .denotesLikeness ∧
      ((d.head.lemma ≠ "tulā" ∧ d.head.lemma ≠ "upamā" ∧ Reads q .instr) ∨
        Reads q .gen)

private def similar (lemma : String) : Graph (Dependency CompareWord) :=
  edge ⟨⟨lemma,.denotesLikeness⟩,[.connection]⟩

-- coverage: 2.3.72 | exactCompare | Standards of independent similarity words take instrumental or genitive. Tulā and upamā retain only the relational genitive.
-- reading: 2.3.72 | exactCompare | Padamañjarī excludes mere indicators such as iva and distinguishes the independent instrument construction. | Analysed governor lemma and denotation, token dependencies and the relation the nominal conveys. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/द्वितीयोऽध्यायः/तृतीयः_पादः
theorem exactCompare : RuleExact "2.3.72" compareCase compareSpec := by
  constructor
  · intro q
    apply findLink
    intro d
    simp only [compareRows,Bool.and_eq_true,relational_iff,beq_iff_eq,List.contains_iff_mem,
      List.mem_cons,List.not_mem_nil,or_false]
    have equivalence : (relational d && d.head.force == .denotesLikeness) = true ↔
        (Relational d ∧ d.head.force = .denotesLikeness) := by simp [relational_iff]
    by_cases h : Relational d ∧ d.head.force = .denotesLikeness
    · rw [if_pos (equivalence.mpr h)]
      by_cases a : d.head.lemma = "tulā" ∨ d.head.lemma = "upamā"
      · rw [if_pos a]
        rcases a with ha | ha <;> simp [single,h.1,h.2,ha]
      · rw [if_neg a]
        simp [pair,h.1,h.2,(not_or.mp a).1,(not_or.mp a).2]
    · rw [if_neg (mt equivalence.mp h)]
      rw [← and_assoc (a := Relational d)]
      simp [issue_iff,h]
  · exact ⟨⟨similar "tulya",.sg,.instr,"ṭā"⟩,by decide⟩
  · exact ⟨⟨similar "tulā",.sg,.instr,"ṭā"⟩,by decide⟩

/-! Each sense below includes its whole synonym class, e.g.
ciraṃ jīvitam, nirāmaya, śam, prayojana and pathya. Madra and bhadra
may themselves be synonyms. A blessing is a reading of the utterance,
not a required optative form. As stated at 2.3.16, svasti in this use
has a special dative, not the present choice. Conversely hita is
included in the choice in a blessing (Padamañjarī 2.3.73).
-/

inductive Wish where
  | ayusya | madra | bhadra | kusala | sukha | artha | hita | other
  deriving DecidableEq

structure Utterance where
  lemma : String
  sense : Wish
  blessing : Bool

def benefactive (d : Dependency Utterance) :=
  relational d && d.head.blessing && d.head.lemma != "svasti" &&
    [Wish.ayusya,.madra,.bhadra,.kusala,.sukha,.artha,.hita].contains d.head.sense

def blessingCase (q : Query (Graph (Dependency Utterance))) :=
  issue q (linked q.input benefactive) [.dat,.gen]

def blessingSpec (q : Query (Graph (Dependency Utterance))) :=
  Related q.input (fun d => Relational d ∧ d.head.blessing = true ∧
    d.head.lemma ≠ "svasti" ∧ d.head.sense ≠ .other) ∧
    (Reads q .dat ∨ Reads q .gen)

private def boon (lemma : String) (w : Wish) : Graph (Dependency Utterance) :=
  edge ⟨⟨lemma,w,true⟩,[.connection]⟩

-- coverage: 2.3.73 | exactBlessing | In blessings with the seven named meanings and their synonyms, dative or genitive on the relational dependent, reserving svasti to 2.3.16.
-- reading: 2.3.73 | exactBlessing | Second interpretation reported by Padamañjarī, counting artha independently. Ca carries optionality rather than the instrumental. | Word identity and sense including synonymy, blessing context, dependent construal and number. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/द्वितीयोऽध्यायः/तृतीयः_पादः
theorem exactBlessing : RuleExact "2.3.73" blessingCase blessingSpec := by
  constructor
  · intro q
    rw [blessingCase,pair,blessingSpec]
    apply and_congr_left'
    apply findLink
    intro d
    cases h : d.head.sense <;> simp [benefactive,relational_iff,h,and_assoc]
  · exact ⟨⟨boon "prayojana" .artha,.sg,.dat,"ṅe"⟩,by decide⟩
  · exact ⟨⟨boon "svasti" .kusala,.sg,.gen,"ṅas"⟩,by decide⟩

end Panini.Certified.CaseOptions
