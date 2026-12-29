import Panini.Certified.CompoundScope
import Panini.Certified.CaseAssignment

/-!
# Compounding under specific published readings

These are **local** readings. For kartṛkaraṇe we take the narrower
interpretation explicitly ascribed to the Bhāṣya by the Bālamanoramā.
For apetāpoḍha... we take Vasu's event-based interpretation, which
differs from the Nyāsa's restriction on the inventory of ablative stems.
No inference from examples alone is used to decide which forms an
alternative, usage-based interpretation would allow.

For the two case constructions the earlier nominal and tatpuruṣa
instructions apply. The ordered arguments of the rule are the inflected
dependent and its governor, not necessarily their linear order in prose.
As in CompoundScope the result keeps both original supports, before
sup elision or the changes involved in forming a surface word. A
descriptive reading also allows the uncombined phrase. A conventional
name of the whole cannot be conveyed by that phrase (Kāśikā on 2.1.44,
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/). Failure at this step does not rule out a different analysis.
-/

namespace Panini.Certified.AttestedLimits

open Panini.Batch
open Panini.Certified.CompoundScope (Term Pair Outcome Annotation Related
  together Subanta HasCase nominal row join)
open Panini.Certified.CaseAssignment (Role Slot)

inductive Use where
  | description | conventionalName
  deriving DecidableEq

structure Proposal where
  members : Pair
  sense : Use
  result : Outcome

/-- Only the matching case can trigger this branch. -/
def alternatives (q : Proposal) (r : Fin 7) : List Outcome :=
  if row q.members.x r then
    join q.members .tatpurusa (q.sense == .description)
  else []

def Construction (q : Proposal) (r : Fin 7) : Prop :=
  HasCase q.members.x r ∧ Related q.members ∧
    (q.result = .compound .tatpurusa [q.members.x.word, q.members.y.word] ∨
    (q.result = .independent [q.members.x.word, q.members.y.word] ∧
      q.sense = .description))

private theorem hasRow (x : Term) (r : Fin 7) :
    row x r = true ↔ HasCase x r := by
  rcases x with ⟨⟨n,s,a⟩,u,j,k,b⟩
  cases a with
  | sup i =>
    simp [row, HasCase, B018.nominalRowSup, B018.caseAt]
    rw [Fin.ext_iff]
    change i.val / 3 = r.val ↔ _
    omega
  | _ => simp [row, HasCase, B018.nominalRow, B018.classify]

private theorem related (p : Pair) : together p = true ↔ Related p := by
  have nom : ∀ t : Term, nominal t = true ↔ Subanta t :=
    fun t => B018.nominalRowExists t.word
  simp [together, Related, nom, and_assoc, eq_comm (a := p.x.unitId)]

private theorem forms (q : Proposal) (r : Fin 7) :
    (alternatives q r).contains q.result = true ↔ Construction q r := by
  cases h : q.sense <;>
    simp [alternatives, List.contains_iff_mem, Construction, join, hasRow,
      related, h, Pair.members]

private def examplePair (x y : String) (i : Fin 21) : Pair :=
  ⟨⟨⟨1,x,.sup i⟩,1,1,1,false⟩,⟨⟨2,y,.sup 0⟩,1,2,2,false⟩⟩

private def descriptive (x y : String) (i : Fin 21) : Proposal :=
  let p := examplePair x y i
  ⟨p,.description,.compound .tatpurusa p.members⟩

/-! ## 2.1.32

Mahābhāṣya ad 2.1.32 considers whether kta has to be stipulated,
giving ahi-hata, nakha-nirbhinna, dātra-lūna and paraśu-cchinna,
but excluding the ktavatu cases. The answer takes bahulam to suffice.
The Bālamanoramā expressly construes this as **kta alone**. See
https://sa.wikisource.org/wiki/महाभाष्यम्/द्वितीयोऽध्यायः/प्रथमः_पादः
and the heading kartṛkaraṇe at the page numbered 2.1.31 below.
We include the accompanying paribhāṣā admitting a kṛt form preceded
by a gati or kāraka. Kta is the suffix of derivation, not the visible
sequence ta. A feminine derivative of a participle retains that
underlying analysis. Kāśikā's much wider sarvopādhi-vyabhicāra reading
admits additional constructions such as gale-copaka. It is not the
interpretation proved here.
-/

inductive Suffix where
  | kta | ktavatu | otherKrt (lex : Nat) | other (lex : Nat)
  deriving DecidableEq

inductive Prior where
  | gati | karaka (role : Role) | other

/-- Outermost-first decomposition of the head. Each layer is a
constituent attached to the expression on its right. The base records
the final derivational suffix, not an earlier affix hidden by a later
one. Other material in an underived base needs no further decomposition. -/
inductive HeadHistory where
  | base (suffix : Suffix)
  | before (kind : Prior) (rest : HeadHistory)

def traceKta : HeadHistory → Bool
  | .base s => s == .kta
  | .before .other _ => false
  | .before _ h => traceKta h

inductive Participial : HeadHistory → Prop where
  | bare : Participial (.base .kta)
  | withGati {h} : Participial h → Participial (.before .gati h)
  | withArgument {h} (r : Role) : Participial h → Participial (.before (.karaka r) h)

theorem traceKta_iff (h : HeadHistory) : traceKta h = true ↔ Participial h := by
  constructor
  · induction h with
    | base s =>
      intro hs
      simp [traceKta] at hs
      subst s
      exact .bare
    | before k h ih =>
      cases k with
      | gati => exact fun e => .withGati (ih e)
      | karaka r => exact fun e => .withArgument r (ih e)
      | other => simp [traceKta]
  · intro p
    induction p with
    | bare => rfl
    | withGati _ ih | withArgument _ _ ih => exact ih

/-- Slots describe the dependencies for which instrumentals are used.
The event index is the occurrence of the governing participial word.
An instrumental of mere cause, e.g. bhikṣābhir uṣitaḥ, does not on
that account supply a kāraka edge. -/
structure Instrumental where
  request : Proposal
  history : HeadHistory
  dependencies : List Slot

def hasActor (q : Instrumental) : Bool :=
  q.dependencies.any fun s =>
    s.nominal == q.request.members.x.word.token &&
    s.predicate == q.request.members.y.word.token &&
    [Role.agent, .instrument].contains s.role

def instrument (q : Instrumental) :=
  hasActor q && traceKta q.history && (alternatives q.request 2).contains q.request.result

def instrumentSpec (q : Instrumental) : Prop :=
  let y := q.request.members.y.word.token
  let x := q.request.members.x.word.token
  ((⟨y,x,.agent⟩ : Slot) ∈ q.dependencies ∨
   (⟨y,x,.instrument⟩ : Slot) ∈ q.dependencies) ∧
    Participial q.history ∧ Construction q.request 2

private theorem dependency (q : Instrumental) :
    hasActor q = true ↔
    ((⟨q.request.members.y.word.token, q.request.members.x.word.token, .agent⟩ : Slot) ∈
      q.dependencies ∨
     (⟨q.request.members.y.word.token, q.request.members.x.word.token, .instrument⟩ : Slot) ∈
      q.dependencies) := by
  simp only [hasActor, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨⟨y,x,r⟩,h,⟨hx,hy⟩,hr⟩
    change x = _ at hx
    change y = _ at hy
    subst x y
    rcases hr with hr | hr <;> change r = _ at hr <;> subst r
    · exact .inl h
    · exact .inr h
  · rintro (h|h)
    · exact ⟨_,h,⟨rfl,rfl⟩,.inl rfl⟩
    · exact ⟨_,h,⟨rfl,rfl⟩,.inr rfl⟩

private def nail : Instrumental :=
  ⟨descriptive "nakha" "nirbhinna" 8, .before .gati (.base .kta), [⟨2,1,.instrument⟩]⟩

-- coverage: 2.1.32 | exactInstrument | An instrumental agent or instrument compounds with kta including gati and kāraka extensions, with the matching phrase alternative for descriptions.
-- reading: 2.1.32 | exactInstrument | Bālamanoramā's explicit kta-only interpretation of the Bhāṣya under bahulam, including the gati and kāraka paribhāṣā | Two nominal supports, semantic grouping, instrumental dependencies, head history before gender inflection and naming sense | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.31.htm
-- connects: Panini.Certified.CompoundScope | Panini.Certified.CaseAssignment | exactInstrument | Actor and instrument slots select the corresponding nominal supports for tatpuruṣa formation.
theorem exactInstrument : RuleExact "2.1.32" instrument instrumentSpec := by
  refine ⟨?_,⟨nail, by decide⟩,⟨⟨descriptive "dātra" "lūnavat" 6,
    .base .ktavatu, [⟨2,1,.instrument⟩]⟩, by decide⟩⟩
  intro q
  simp only [instrument, Bool.and_eq_true, dependency, traceKta_iff, forms,
    and_assoc, instrumentSpec]

example : instrument {nail with dependencies := [⟨3,1,.instrument⟩]} = false ∧
    instrument {nail with dependencies := []} = false ∧
    instrument ⟨descriptive "ahi" "hata" 6, .base .kta, [⟨2,1,.agent⟩]⟩ = true := by decide


/-! ## 2.1.38

Vasu, *The Aṣṭādhyāyī of Pāṇini*, vol. I, pp. 282–283, reads
alpaśas as an event proceeding by small degrees. His contrast is
with a violent sudden fall from a building. This is a substantive
choice of reading, **not** a synonym for rare usage. Under the Nyāsa
on the page numbered 2.1.37, only a few ablative bases participate.
That alternative supplies no exhaustive inventory there.
https://wilbourhall.org/pdfs/chandravasu/book2.pdf#page=40
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.37.htm

The event contour is part of the semantic interpretation of the
right member in relation to the ablative. It is not reconstructed
from the lexical choice of the left member. Lexical keys in this
construction are whole prātipadika citations before gender inflection.
-/

inductive Change where
  | bySmallDegrees | abrupt | other
  deriving DecidableEq

structure Separation where
  request : Proposal
  contour : Change

def departures := ["apeta","apoḍha","mukta","patita","apatrasta"]

def departure (q : Separation) :=
  if q.contour == .bySmallDegrees &&
      departures.contains q.request.members.y.word.stem then
    (alternatives q.request 4).contains q.request.result
  else false

def departureSpec (q : Separation) : Prop :=
  let y := q.request.members.y.word.stem
  q.contour = .bySmallDegrees ∧
    (y = "apeta" ∨ y = "apoḍha" ∨ y = "mukta" ∨ y = "patita" ∨ y = "apatrasta") ∧
    Construction q.request 4

-- coverage: 2.1.38 | exactDeparture | A gradual event licenses the five specified heads with an ablative, retaining the descriptive alternative.
-- reading: 2.1.38 | exactDeparture | S. C. Vasu pp. 282–283 takes alpaśas as proceeding by small degrees, unlike the lexical limitation in the Nyāsa | Two nominal supports, head lemma, semantic grouping, event contour, descriptive or naming sense and proposed output | https://sanskritvidya.com/panini/2/1/38
theorem exactDeparture : RuleExact "2.1.38" departure departureSpec := by
  refine ⟨?_, ⟨⟨descriptive "svarga" "patita" 12,.bySmallDegrees⟩,by decide⟩,
    ⟨⟨descriptive "prāsāda" "patita" 12,.abrupt⟩,by decide⟩⟩
  intro q
  rw [departure, departureSpec, ← forms]
  simp [departures, and_assoc]

example : departure ⟨descriptive "svarga" "patita" 12,.abrupt⟩ = false ∧
    departure ⟨descriptive "svarga" "patita" 3,.bySmallDegrees⟩ = false ∧
    departure ⟨descriptive "svarga" "gata" 12,.bySmallDegrees⟩ = false := by decide


/-! ## 2.1.72

The Puṣpā text of the Kāśikā prescribes **whole expressions** here,
including exceptional word order and ready-made shapes. Ca prevents
forming a further compound with the result. For example, attaching
parama to the already designated mayūravyaṃsaka is blocked. This is
a designation, not an option to build a two-nominal construction by
the preceding machinery. Neither a universal co-reference test nor a
universal pair of sups would work for the quoted commands.

A key identifies an entire lexical entry in the cited sense, using
the citation spellings of this edition, including any citation ending.
Here एहियवम् is the pause form of एहियवं before वर्तते.
These are not text fragments sought in running Sanskrit. The spelling
of a quotation as a single lexical item is given by the lexicon. The
Nyāsa explains both that the ehi group names the activity in which
the utterance occurs and that the uddhara group can apply even without
continuity. Bhindhilavaṇā and the concluding single-command expressions
likewise name the activity. See mayūravyaṃsakādayaś ca on
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.71.htm .

The gaṇa is open. Independent dictionary evidence for its **additional**
lexemes distinguishes ordinary fixed idioms, lexicalized quotations
(gaṇasūtra 18) and further jahi-object expressions (gaṇasūtra 19).
The Siddhāntakaumudī adds एहिपचम् to the ehi group, so its citation
is reserved below as well. See https://sanskritvidya.com/panini/2/1/72 .
An additional lexicalized quotation still has to name the activity
in which the words are uttered, whether or not speech is continuous.
This also covers a quotation of two finite verbs in that class.
The local designation does not purport to generate that evidence by
predicting which verbs and objects speakers have lexicalized. It checks
the speaker and repetition conditions even for such further entries.
The regular pair of finite verbs in gaṇasūtra 20 needs no such extension
of the lexicon. We apply it to the supplied analyses of the two words
and to the meaning of continuity, with no restriction to the examples.
Only extensions need the separate origin field. In the printed series
the whole lexical citation already determines its source analysis.
-/

def ordinary : List String :=
  ["मयूरव्यंसकः","छात्रव्यंसकः","काम्बोजमुण्डः","यवनमुण्डः",
   "उच्चावचम्","उच्चनीचम्","अचितोपचितम्","अवचितपराचितम्","निश्चप्रचम्","अकिंचनम्",
   "स्नात्वाकालकः","पीत्वास्थिरकः","भुक्त्वासुहितः","प्रोष्यपापीयान्","उत्पत्यपाकला",
   "निपत्यरोहिणी","निषण्णश्यामा","अपेहिप्रसवा","इहपञ्चमी","इहद्वितीया"]

def vedicOnly : List String :=
  ["हस्तेगृह्य","पादेगृह्य","लाङ्गलेगृह्य","पुनर्दाय"]

def citedActivity : List String :=
  ["एहीडम्","एहियवम्","एहिपचम्","एहिवाणिजा","अपेहिवाणिजा","प्रेहिवाणिजा",
   "एहिस्वागता","अपेहिस्वागता","प्रेहिस्वागता","एहिद्वितीया","अपेहिद्वितीया",
   "इहवितर्का","प्रोहकटा","अपोहकटा","प्रोहकर्दमा","अपोहकर्दमा","उद्धरचूडा",
   "आहरचेला","आहरवसना","आहरवनिता","कृन्तविचक्षणा","उद्धरोत्सृजा","उद्धमविधमा",
   "उत्पचविपचा","उत्पतनिपता","भिन्धिलवणा","छिन्धिविचक्षणा","पचलवणा","पचप्रकूटा"]

def jahi : List String :=
  ["जहिजोडः","उज्जहिजोडः","जहिस्तम्बः","उज्जहिस्तम्बः"]

/-- These names have the analysis of a pair of finite forms in the
gaṇa itself. Utpacavipacā also occurs independently in citedActivity. -/
def continuousExamples : List String :=
  ["अश्नीतपिबता","पचतभृज्जता","खादतमोदता","खादतवमता","खादताचमता",
   "आहरनिवपा","आवपनिष्किरा","उत्पचविपचा"]

def printed := ordinary ++ vedicOnly ++ citedActivity ++ jahi ++ continuousExamples

inductive Denotation where
  | containingActivity | speaker | other
  deriving DecidableEq

/-- Analysis of a whole expression. The first constructor is reserved
for ordinary, unquoted idioms. The second identifies the object of
the second-person singular imperative jahi (possibly prefixed).
Repetition concerns the speech event, not the number of blows.
The third supplies the two inflectional analyses of quoted speech.
In the open dictionary it attests a lexicalized ehi-type quotation.
Even without such an entry two finite forms can name a continuous
activity by gaṇasūtra 20. -/
inductive Source where
  | idiom
  | jahiObject (preverbs : List String) (object : String)
  | twoWords (left right : B018.Affix)
  deriving DecidableEq

/-- Separate lexical sources can support different analyses of the
same string. A citation *and* its source analysis must agree. -/
structure Whole where
  token : Nat
  key : String
  vedic : Bool
  denotation : Denotation
  habitual : Bool
  continuous : Bool
  origin : Source
  more : List (String × Source)
  proposed : Annotation

def twoFinite : Source → Bool
  | .twoWords (.ting _) (.ting _) => true
  | _ => false

def matchedExtra (q : Whole) :=
  !printed.contains q.key && q.more.contains (q.key,q.origin)

def asJahi : Source → Bool
  | .jahiObject _ _ => true
  | _ => false

def asQuotation : Source → Bool
  | .twoWords _ _ => true
  | _ => false

def lexicalGate (q : Whole) : Bool :=
  let extra := matchedExtra q
  let activity := q.denotation == .containingActivity
  ordinary.contains q.key ||
    (q.vedic && vedicOnly.contains q.key) ||
    (activity && (citedActivity.contains q.key || (extra && asQuotation q.origin))) ||
    (q.denotation == .speaker && q.habitual &&
      (jahi.contains q.key || (extra && asJahi q.origin))) ||
    (activity && q.continuous &&
      (continuousExamples.contains q.key || (!printed.contains q.key && twoFinite q.origin))) ||
    (extra && q.origin == .idiom)

def designate (q : Whole) : Option Annotation :=
  if lexicalGate q then some ⟨q.token,q.key,.tatpurusa,false⟩ else none

def mayura (q : Whole) := designate q == some q.proposed

def Uttered (q : Whole) : Prop :=
  q.denotation = .speaker ∧ q.habitual = true

def Ongoing (q : Whole) : Prop :=
  q.denotation = .containingActivity ∧ q.continuous = true

def More (q : Whole) : Prop :=
  q.key ∉ printed ∧ (q.key,q.origin) ∈ q.more ∧
  (q.origin = .idiom ∨
    ((∃ ps obj, q.origin = .jahiObject ps obj) ∧ Uttered q) ∨
    ((∃ a b, q.origin = .twoWords a b) ∧ q.denotation = .containingActivity))

def LexicalSource (q : Whole) : Prop :=
  q.key ∈ ordinary ∨ (q.key ∈ vedicOnly ∧ q.vedic = true) ∨
    (q.key ∈ citedActivity ∧ q.denotation = .containingActivity) ∨
    (q.key ∈ jahi ∧ Uttered q) ∨
    (q.key ∈ continuousExamples ∧ Ongoing q) ∨
    (q.key ∉ printed ∧ Ongoing q ∧
      ∃ i j, q.origin = .twoWords (.ting i) (.ting j)) ∨ More q

def mayuraSpec (q : Whole) : Prop :=
  LexicalSource q ∧ q.proposed.token = q.token ∧ q.proposed.key = q.key ∧
    q.proposed.label = .tatpurusa ∧ q.proposed.furtherCompounding = false

private theorem bothFinite (s : Source) :
    twoFinite s = true ↔ ∃ i j, s = .twoWords (.ting i) (.ting j) := by
  cases s with
  | twoWords a b => cases a <;> cases b <;> simp [twoFinite]
  | _ => simp [twoFinite]

private theorem more_iff (q : Whole) : More q ↔
    matchedExtra q = true ∧
      (q.origin = .idiom ∨ (asJahi q.origin = true ∧ Uttered q) ∨
        (asQuotation q.origin = true ∧ q.denotation = .containingActivity)) := by
  cases h : q.origin <;> simp [More, matchedExtra, asJahi, asQuotation, h, and_assoc]

private theorem licensed (q : Whole) : lexicalGate q = true ↔ LexicalSource q := by
  rw [LexicalSource, more_iff]
  simp [lexicalGate, Uttered, Ongoing, ← bothFinite, and_or_left, or_and_right,
    and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm]

private def peacock : Whole :=
  ⟨1,"मयूरव्यंसकः",false,.other,false,false,.idiom,[],
    ⟨1,"मयूरव्यंसकः",.tatpurusa,false⟩⟩

-- coverage: 2.1.72 | exactMayura | Designate whole mayūravyaṃsakādi expressions as tatpuruṣas closed to further compounding, with the Vedic and quotation restrictions.
-- reading: 2.1.72 | exactMayura | Puṣpā Kāśikā's whole-expression prescription, restrictive ca and gaṇasūtras 18–20 as explained in Nyāsa, including the Kaumudī's ehipacam | Citation identity, register, interpretation of the quoted speech, source morphology and independent lexical extensions including further quotations and jahi-object idioms | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
theorem exactMayura : RuleExact "2.1.72" mayura mayuraSpec := by
  refine ⟨?_,⟨peacock, by decide⟩,
    ⟨{peacock with proposed := {peacock.proposed with furtherCompounding := true}},by decide⟩⟩
  intro q
  rcases q with ⟨i,k,v,d,h,c,s,m,⟨j,w,l,f⟩⟩
  unfold mayura designate mayuraSpec
  split
  · rename_i hgate
    simp [(licensed _).mp hgate, eq_comm (a := i), eq_comm (a := k),
      eq_comm (b := l), eq_comm (b := f)]
  · rename_i hgate
    rw [licensed] at hgate
    simp [hgate]


private def cited (k : String) : Whole :=
  {peacock with key := k, proposed := ⟨1,k,.tatpurusa,false⟩}

/-- Every additional lexicalized quotation has the same semantic test
as the printed ehi examples. This does not require continuity or a
particular combination of endings. -/
theorem additionalQuotation (q : Whole) (a b : B018.Affix)
    (fresh : q.key ∉ printed) (origin : q.origin = .twoWords a b)
    (entry : (q.key, .twoWords a b) ∈ q.more) :
    lexicalGate q = true ↔ q.denotation = .containingActivity := by
  have absent := fresh
  simp [printed] at absent
  rcases absent with ⟨o,v,c,j,f⟩
  rw [licensed]
  simp [LexicalSource, More, Ongoing, o, v, c, j, f, origin, fresh, entry]
  exact fun h _ _ _ _ _ => h

theorem ehipacam :
    let x := cited "एहिपचम्"
    let q := {x with origin := .twoWords (.ting 3) (.ting 3)}
    mayura {q with denotation := .containingActivity} = true ∧
    mayura q = false ∧
    mayura {x with more := [(x.key,.idiom)]} = false := by decide

example :
    let v := cited "पुनर्दाय"
    let j := {cited "उज्जहिजोडः" with denotation := .speaker}
    let z := {cited "अश्नीतपिबता" with denotation := .containingActivity}
    mayura {v with vedic := true} = true ∧
    mayura {v with more := [(v.key,v.origin)]} = false ∧
    mayura j = false ∧ mayura {j with habitual := true} = true ∧
    mayura z = false ∧ mayura {z with continuous := true} = true ∧
    mayura {cited "उद्धरोत्सृजा" with denotation := .containingActivity} = true := by
  decide

end Panini.Certified.AttestedLimits

