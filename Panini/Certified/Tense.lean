import Panini.RuleExact

/-!
# Past, recollection and speech situations

Local licensing at the level of affixes in the Kāśikā on 3.2.95–127.
A query asks which effect belongs to this rule at this stage. Rules
cited as exceptions can override an earlier licence. Selection between
competing rules, independent vārttikas, assignment of a kṛt suffix to
a semantic role under 3.4, and subsequent morphology are separate.

Times are ordinals in the speaker's discourse, with the beginning of
today and the contextual lower bound for "near" supplied. Alternatives
represent the entire temporal construal, including mixed reference
such as "today or yesterday". An open interval need not have begun.
-/
namespace Panini.Certified.Tense

structure Span where
  start : Nat
  duration : Option Nat
  deriving Repr

def finish (s : Span) := s.duration.map (s.start + ·)

structure Calendar where
  now : Nat
  dawn : Nat
  recent : Nat
  first : Span
  more : List Span := []

def times (t : Calendar) := t.first :: t.more

def before (t : Calendar) (b : Nat) :=
  (times t).all fun s => (finish s).any (· < b)

def going (t : Calendar) := (times t).all fun s =>
  decide (s.start ≤ t.now) && !(finish s).any (· < t.now)

def Past (t : Calendar) : Prop :=
  ∀ s ∈ times t, ∃ f, finish s = some f ∧ f < t.now

def Earlier (t : Calendar) : Prop :=
  Past t ∧ ∀ s ∈ times t, ∀ f, finish s = some f → f < t.dawn

def Present (t : Calendar) : Prop :=
  ∀ s ∈ times t, s.start ≤ t.now ∧ ∀ f, finish s = some f → t.now ≤ f

def Near (t : Calendar) : Prop := ∀ s ∈ times t, t.recent ≤ s.start

def older (t : Calendar) := before t (min t.now t.dawn)

theorem before_iff (t : Calendar) (b : Nat) :
    before t b ↔ ∀ s ∈ times t, ∃ f, finish s = some f ∧ f < b := by
  simp only [before, List.all_eq_true]
  apply forall_congr'
  intro s
  cases finish s <;> simp

theorem past_iff (t : Calendar) : before t t.now ↔ Past t :=
  before_iff t t.now

theorem older_iff (t : Calendar) : older t ↔ Earlier t := by
  rw [older, before_iff]
  constructor
  · intro h
    constructor
    · intro s hs
      obtain ⟨f,hf,lt⟩ := h s hs
      exact ⟨f,hf,by omega⟩
    · intro s hs f hf
      obtain ⟨g,hg,lt⟩ := h s hs
      rw [hf] at hg
      cases hg
      omega
  · rintro ⟨p,n⟩ s hs
    obtain ⟨f,hf,lt⟩ := p s hs
    have := n s hs f hf
    exact ⟨f,hf,by omega⟩

theorem going_iff (t : Calendar) : going t ↔ Present t := by
  simp only [going, Present, List.all_eq_true]
  apply forall_congr'
  intro s
  cases finish s <;> simp [Nat.not_lt]

/-- Lexical identities are dhātupāṭha readings. The remaining roots and
affixes are unrestricted and distinguished by their own identifiers. -/
inductive Root where
  | yudh | krn | jan | sun | yaj | jr | other (id : Nat)
  deriving DecidableEq, Repr

inductive Sign where
  | lun | lan | lat | lit | lrt | kvanip | da | kta | ktavatu | ngvanip | atrn
  | kanac | kvasu | shatr | shanac | other (id : Nat)
  deriving DecidableEq, Repr

/-- An optional step can leave further selection to independent rules.
Retention of an explicit source affix uses that affix itself. -/
inductive Effect where
  | give (s : Sign)
  | cancel (s : Sign)
  | defer
  deriving DecidableEq, Repr

open Effect

inductive Register where
  | bhasa | chandas
  deriving DecidableEq

structure Base where
  time : Calendar
  result : Effect
  root : Root := .other 0
  speech : Register := .bhasa

def offer (q : Base) (gate : Bool) (menu : List Effect) : Bool :=
  (if gate then menu else []).contains q.result

theorem offer_iff (q : Base) (gate : Bool) (menu : List Effect) :
    offer q gate menu ↔ gate = true ∧ q.result ∈ menu := by
  cases gate <;> simp [offer]

private def yesterday : Calendar := ⟨40,30,20,⟨22,some 2⟩,[]⟩
private def today : Calendar := ⟨40,30,20,⟨35,some 2⟩,[]⟩
private def mixed : Calendar := { yesterday with more := [today.first] }
private def current : Calendar := { today with first := ⟨32,none⟩ }
private def atTime (t : Calendar) (a : Sign) : Base := ⟨t,give a,.other 0,.bhasa⟩


/-- The plain default is earlier than speech. Anadyatana must exclude
today altogether. The heading, examples and the sūtra itself read laṅ
in 3.2.111 despite luṅ in the transcription of the explanatory text. -/
def aorist (q : Base) := offer q (before q.time q.time.now) [give .lun]
def imperfect (q : Base) := offer q (older q.time) [give .lan]
def ongoing (q : Base) := offer q (going q.time) [give .lat]

def AoristLaw (q : Base) := Past q.time ∧ q.result = give .lun
def ImperfectLaw (q : Base) := Earlier q.time ∧ q.result = give .lan
def OngoingLaw (q : Base) := Present q.time ∧ q.result = give .lat

-- coverage: 3.2.110 | exactPast | Luṅ in the past before more specific prescriptions.
-- reading: 3.2.110 | exactPast | Kāśikā on bhūte without the additional vārttika for vas | Any dhātu with time alternatives, speech and day boundaries, proposed effect | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactPast : RuleExact "3.2.110" aorist AoristLaw := by
  refine ⟨?_, ⟨atTime mixed .lun,rfl⟩, ⟨atTime current .lun,rfl⟩⟩
  intro q
  simp [aorist, AoristLaw, offer_iff, past_iff]

-- coverage: 3.2.111 | exactEarlier | Laṅ for wholly non-today past reference, excluding mixed dates.
-- reading: 3.2.111 | exactEarlier | Kāśikā on the bahuvrīhi reading before the parokṣa exception | Any dhātu with time alternatives, speech and day boundaries, proposed effect | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactEarlier : RuleExact "3.2.111" imperfect ImperfectLaw := by
  refine ⟨?_, ⟨atTime yesterday .lan,rfl⟩, ⟨atTime mixed .lan,rfl⟩⟩
  intro q
  simp [imperfect, ImperfectLaw, offer_iff, older_iff]

-- coverage: 3.2.123 | exactPresent | Laṭ for an action begun and not yet over at speech time.
-- reading: 3.2.123 | exactPresent | Kāśikā on prārabdha and aparisamāpta, completion instants included in the event | Any dhātu with time alternatives, speech and day boundaries, proposed effect | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactPresent : RuleExact "3.2.123" ongoing OngoingLaw := by
  refine ⟨?_, ⟨atTime current .lat,rfl⟩, ⟨atTime today .lat,rfl⟩⟩
  intro q
  simp [ongoing, OngoingLaw, offer_iff, going_iff]

/-!
An upapada list is a parsed relation. Each pair associates the cue with
the event it qualifies. Recall is a semantic class including all memory
expressions. Yat marks the complement of such a recollection, distinct
from a conditional particle. An edge in signs is the speaker's intended
relation "action x serves as a sign identifying action y". Question
times record the particular questions being answered, indexed by
the action under discussion. Perceptions are events for which the
speaker regards the participants as directly apprehended through the
action. Person and objective visibility alone do not decide that.
-/
inductive Cue where
  | recall | yat | ha | shashvat | sma | nanu | na | nu | pura | other (id : Nat)
  deriving DecidableEq

structure Scene extends Base where
  event : Nat := 0
  words : List (Nat × Cue) := []
  signs : List (Nat × Nat) := []
  perceptions : List Nat := []
  questions : List Nat := []
  answersTo : List (Nat × Nat) := []

def has (q : Scene) (w : Cue) := (q.words.filterMap fun p =>
  if p.1 == q.event then some p.2 else none).contains w

def Word (q : Scene) (w : Cue) := (q.event,w) ∈ q.words

theorem has_iff (q : Scene) (w : Cue) : has q w ↔ Word q w := by
  simp [has, Word, List.mem_filterMap]

private def situate (t : Calendar) (a : Sign) (ws : List Cue) : Scene :=
  { toBase := atTime t a, words := ws.map fun w => (0,w) }


def recall (q : Scene) :=
  offer q.toBase (has q .recall && older q.time) [give .lrt]

def ban (q : Scene) :=
  offer q.toBase (has q .yat && recall {q with result := give .lrt}) [cancel .lrt]

def linked (q : Scene) := q.signs.any fun p =>
  p.1 != p.2 && (p.1 == q.event || p.2 == q.event)

def pairRecall (q : Scene) :=
  offer q.toBase (linked q && has q .recall && older q.time) [give .lan, give .lrt]

def Remembered (q : Scene) := Word q .recall ∧ Earlier q.time
def Recollection (q : Scene) := Remembered q ∧ q.result = give .lrt
def Veto (q : Scene) := Word q .yat ∧ Remembered q ∧ q.result = cancel .lrt
def Expectation (q : Scene) := ∃ x y, (x,y) ∈ q.signs ∧ x ≠ y ∧ (x = q.event ∨ y = q.event)
def Choice (q : Scene) :=
  Expectation q ∧ Remembered q ∧ (q.result = give .lan ∨ q.result = give .lrt)

theorem linked_iff (q : Scene) : linked q ↔ Expectation q := by
  simp [linked, Expectation, List.any_eq_true]

private def remembered := situate yesterday .lrt [.recall]
private def quoted : Scene :=
  { situate yesterday .lrt [.recall,.yat] with result := cancel .lrt }

-- coverage: 3.2.112 | exactRecall | Lṛṭ in place of ordinary laṅ in recollection of a wholly non-today past.
-- reading: 3.2.112 | exactRecall | Kāśikā on abhijñā as memory including synonyms, prior to 113 and 114 | Analyzed event and dates, linked upapadas including all recall expressions, proposed effect | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactRecall : RuleExact "3.2.112" recall Recollection := by
  refine ⟨?_, ⟨remembered,rfl⟩, ⟨situate mixed .lrt [.recall],rfl⟩⟩
  intro q
  simp [recall, offer_iff, has_iff, older_iff, Remembered, Recollection]

-- coverage: 3.2.113 | exactRecallBan | Cancel the lṛṭ licensed by 112 when the memory complement has yat.
-- reading: 3.2.113 | exactRecallBan | Kāśikā on yacchabda, before the optional reauthorization in 114 | Analyzed event and dates, linked upapadas including all recall expressions, proposed effect | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactRecallBan : RuleExact "3.2.113" ban Veto := by
  refine ⟨?_, ⟨quoted,rfl⟩, ⟨{quoted with words := [(0,.yat)]},rfl⟩⟩
  intro q
  simp [ban, offer_iff, has_iff, exactRecall.iff_spec, Recollection, Remembered,
    Veto, Word, and_assoc]

-- coverage: 3.2.114 | exactExpectation | Both lṛṭ and laṅ in recollection with speaker expectancy, with or without yat.
-- reading: 3.2.114 | exactExpectation | Kāśikā on ubhayatra vibhāṣā in a lakṣya and lakṣaṇa relation, per target verb | Analyzed event and dates, linked upapadas including all recall expressions, proposed effect and speaker-intended sign relations between actions | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactExpectation : RuleExact "3.2.114" pairRecall Choice := by
  refine ⟨?_, ⟨{quoted with result := give .lrt, signs := [(0,1)]},rfl⟩,
    ⟨remembered,rfl⟩⟩
  intro q
  simp [pairRecall, offer_iff, linked_iff, has_iff, older_iff, Choice, Remembered, and_assoc]

def seen (q : Scene) := q.perceptions.contains q.event
def distant (q : Scene) := !seen q && older q.time

def Indirect (q : Scene) := q.event ∉ q.perceptions ∧ Earlier q.time

theorem distant_iff (q : Scene) : distant q ↔ Indirect q := by
  simp [distant, seen, Indirect, older_iff]

def perfect (q : Scene) := offer q.toBase (distant q) [give .lit]

def history (q : Scene) := offer q.toBase
  ((has q .ha || has q .shashvat) && distant q) [give .lan, give .lit]

def nearQuery (q : Scene) := offer q.toBase
  (q.questions.contains q.event && (times q.time).all (fun s => s.start ≥ q.time.recent)
   && distant q) [give .lan, give .lit]

def PerfectLaw (q : Scene) := Indirect q ∧ q.result = give .lit
def BothPasts (q : Scene) := Indirect q ∧ (q.result = give .lan ∨ q.result = give .lit)
def HistoryLaw (q : Scene) := (Word q .ha ∨ Word q .shashvat) ∧ BothPasts q
def QuestionLaw (q : Scene) := q.event ∈ q.questions ∧ Near q.time ∧ BothPasts q

-- coverage: 3.2.115 | exactPerfect | Liṭ for wholly non-today past events lacking speaker apprehension.
-- reading: 3.2.115 | exactPerfect | Kāśikā on parokṣa in all persons, excluding the extra vārttika on denial | Event time alternatives and speaker perception of participants via the event, proposed effect | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactPerfect : RuleExact "3.2.115" perfect PerfectLaw := by
  refine ⟨?_, ⟨situate yesterday .lit [],rfl⟩,
    ⟨{situate yesterday .lit [] with perceptions := [0]},rfl⟩⟩
  intro q
  simp [perfect, offer_iff, distant_iff, PerfectLaw]

-- coverage: 3.2.116 | exactHistory | Both laṅ and liṭ for parokṣa past outside today with ha or śaśvat.
-- reading: 3.2.116 | exactHistory | Kāśikā on ca retaining the liṭ of 115 | Analyzed verb, dates, perceived events, linked cues and proposed effect | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactHistory : RuleExact "3.2.116" history HistoryLaw := by
  refine ⟨?_, ⟨situate yesterday .lan [.shashvat],rfl⟩,
    ⟨situate today .lit [.ha],rfl⟩⟩
  intro q
  simp [history, offer_iff, distant_iff, has_iff, HistoryLaw, BothPasts, and_assoc]

-- coverage: 3.2.117 | exactNearQuestion | Both laṅ and liṭ in a question about recent non-today parokṣa past.
-- reading: 3.2.117 | exactNearQuestion | Kāśikā on āsannakāla qualifying the matter asked about | Contextual recency boundary, event dates, speaker perception, interrogative scope, proposed effect | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactNearQuestion : RuleExact "3.2.117" nearQuery QuestionLaw := by
  refine ⟨?_, ⟨{situate yesterday .lan [] with questions := [0]},rfl⟩,
    ⟨{situate {yesterday with recent := 25} .lit [] with questions := [0]},rfl⟩⟩
  intro q
  simp [nearQuery, offer_iff, distant_iff, QuestionLaw, Near, BothPasts, and_assoc]


def smaPresent (direct : Bool) (q : Scene) := offer q.toBase
  (has q .sma && (seen q == direct) && older q.time) [give .lat]

def SmaIndirect (q : Scene) := Word q .sma ∧ Indirect q ∧ q.result = give .lat
def SmaDirect (q : Scene) :=
  Word q .sma ∧ q.event ∈ q.perceptions ∧ Earlier q.time ∧ q.result = give .lat

-- coverage: 3.2.118 | exactSmaIndirect | Laṭ with sma in the non-today parokṣa past.
-- reading: 3.2.118 | exactSmaIndirect | Kāśikā on sma as the exception to liṭ, allowing purā alongside | Verb, time alternatives, event-indexed particles, speaker perception and proposed effect | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactSmaIndirect : RuleExact "3.2.118" (smaPresent false) SmaIndirect := by
  refine ⟨?_, ⟨situate yesterday .lat [.sma,.pura],rfl⟩,
    ⟨situate yesterday .lit [.sma],rfl⟩⟩
  intro q
  simp [smaPresent, offer_iff, has_iff, seen, older_iff, SmaIndirect, Indirect, and_assoc]

-- coverage: 3.2.119 | exactSmaDirect | Extend laṭ with sma to the directly apprehended non-today past.
-- reading: 3.2.119 | exactSmaDirect | Kāśikā on aparokṣa as adding the complementary perception case | Verb, time alternatives, event-indexed particles, speaker perception and proposed effect | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactSmaDirect : RuleExact "3.2.119" (smaPresent true) SmaDirect := by
  refine ⟨?_, ⟨{situate yesterday .lat [.sma] with perceptions := [0]},rfl⟩,
    ⟨situate yesterday .lat [.sma],rfl⟩⟩
  intro q
  simp [smaPresent, offer_iff, has_iff, seen, older_iff, SmaDirect, and_assoc]

def replying (q : Scene) := q.answersTo.any fun p => p.1 == q.event && p.2 < q.time.now

def Reply (q : Scene) := ∃ t, (q.event,t) ∈ q.answersTo ∧ t < q.time.now

theorem replying_iff (q : Scene) : replying q ↔ Reply q := by
  simp [replying, List.any_eq_true, Reply]
  constructor
  · rintro ⟨x,t,h,rfl,ht⟩
    exact ⟨t,h,ht⟩
  · rintro ⟨t,h,ht⟩
    exact ⟨_,t,h,rfl,ht⟩

def nanu (q : Scene) := offer q.toBase
  (replying q && has q .nanu && before q.time q.time.now) [give .lat]

def naNu (q : Scene) := offer q.toBase
  (replying q && (has q .na || has q .nu) && before q.time q.time.now) [give .lat, give .lun]

def AnswerLaw (q : Scene) :=
  Reply q ∧ Word q .nanu ∧ Past q.time ∧ q.result = give .lat

def VariantAnswer (q : Scene) :=
  Reply q ∧ (Word q .na ∨ Word q .nu) ∧ Past q.time ∧
    (q.result = give .lat ∨ q.result = give .lun)

/-- The commentary explicitly drops both anadyatana and parokṣa in
120 and continues plain bhūte in 121. The latter's nonapplication
branch shows the ordinary luṅ against which this exception operates.
Any independent, more specific rule is a separate step. -/
private def answered (a : Sign) (w : Cue) : Scene :=
  {situate today a [w] with answersTo := [(0,39)]}

-- coverage: 3.2.120 | exactNanu | Laṭ with nanu when replying to a preceding question about any past.
-- reading: 3.2.120 | exactNanu | Kāśikā on bhūtasāmānya and laṭ as an exception to luṅ | Event and dates, linked particles and times of questions being answered, proposed effect | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactNanu : RuleExact "3.2.120" nanu AnswerLaw := by
  refine ⟨?_, ⟨answered .lat .nanu,rfl⟩, ⟨situate today .lat [.nanu],rfl⟩⟩
  intro q
  simp [nanu, offer_iff, has_iff, replying_iff, past_iff, AnswerLaw, and_assoc]

-- coverage: 3.2.121 | exactNaNu | Optional laṭ against ordinary luṅ with either na or nu in the past answer.
-- reading: 3.2.121 | exactNaNu | Kāśikā on pr̥ṣṭaprativacana continuing and the general past default | Event and dates, linked particles and times of questions being answered, proposed effect | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactNaNu : RuleExact "3.2.121" naNu VariantAnswer := by
  refine ⟨?_, ⟨answered .lun .na,rfl⟩, ⟨answered .lat .nanu,rfl⟩⟩
  intro q
  simp [naNu, offer_iff, has_iff, replying_iff, past_iff, VariantAnswer, and_assoc]

def oldNarrative (q : Scene) := offer q.toBase
  (older q.time && has q .pura && !has q .sma) [give .lun, give .lat, defer]

def PuraLaw (q : Scene) :=
  Earlier q.time ∧ Word q .pura ∧ ¬Word q .sma ∧
    (q.result = give .lun ∨ q.result = give .lat ∨ q.result = defer)

-- coverage: 3.2.122 | exactPura | With purā without sma in the non-today past, give luṅ or laṭ or defer to applicable independent rules.
-- reading: 3.2.122 | exactPura | Kāśikā on anadyatana resumed and other endings yathāviṣayam | Verb and time alternatives, linked particles, proposed local effect including nonapplication | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactPura : RuleExact "3.2.122" oldNarrative PuraLaw := by
  refine ⟨?_, ⟨situate yesterday .lun [.pura],rfl⟩,
    ⟨situate yesterday .lun [.pura,.sma],rfl⟩⟩
  intro q
  have absent : has q .sma = false ↔ ¬Word q .sma := by
    rw [← has_iff]
    cases has q .sma <;> decide
  simp [oldNarrative, offer_iff, older_iff, has_iff, PuraLaw, and_assoc, absent]


/-!
### Agent suffixes in the past

Upapadas here are the full list construed with the verb. Vibhakti
belongs to the analysis before compounding. Objecthood is supplied
separately. In particular yudh with an object has the implied causative
sense described in the Kāśikā. Saha is the indeclinable. The preverb
list contains only actual upasargas, in order from the nearest out.
Designation as a name concerns the whole derivative. The additional
attestations of 3.2.101 have independent grounds.
-/
inductive Noun where
  | rajan | saha | other (id : Nat)
  deriving DecidableEq

inductive Ending where
  | fifth | seventh | other
  deriving DecidableEq

structure Companion where
  word : Noun
  ending : Ending
  object : Bool
  genus : Bool

inductive Prefix where
  | anu | other (id : Nat)
  deriving DecidableEq

structure Compound extends Base where
  terms : List Companion
  preverbs : List Prefix := []
  name : Bool := false

def agentSuffix (q : Compound) (rs : List Root) (s : Sign) (gate : Bool) :=
  offer q.toBase (gate && rs.contains q.root && before q.time q.time.now) [give s]

theorem agentSuffix_iff (q : Compound) (rs : List Root) (s : Sign) (g : Bool) :
    agentSuffix q rs s g ↔
      g = true ∧ q.root ∈ rs ∧ Past q.time ∧ q.result = give s := by
  simp [agentSuffix, offer_iff, past_iff, and_assoc]

def king (q : Compound) := agentSuffix q [.yudh,.krn] .kvanip
  ((q.terms.filter (·.object)).map Companion.word |>.contains .rajan)

def together (q : Compound) :=
  agentSuffix q [.yudh,.krn] .kvanip ((q.terms.map Companion.word).contains .saha)

def KvanipLaw (q : Compound) :=
  (q.root = .yudh ∨ q.root = .krn) ∧ Past q.time ∧ q.result = give .kvanip
def KingLaw (q : Compound) :=
  (∃ c ∈ q.terms, c.object = true ∧ c.word = .rajan) ∧ KvanipLaw q
def TogetherLaw (q : Compound) :=
  (∃ c ∈ q.terms, c.word = .saha) ∧ KvanipLaw q

private def withTerm (r : Root) (a : Sign) (c : Companion) : Compound :=
  {toBase := {atTime today a with root := r}, terms := [c]}

-- coverage: 3.2.95 | exactKing | Kvanip for past yudh or kṛñ with rājan itself as object.
-- reading: 3.2.95 | exactKing | Kāśikā on karmaṇi and implied causation for transitive yudh | Root identity, time alternatives, candidate affix and analyzed upapadas with objecthood | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactKing : RuleExact "3.2.95" king KingLaw := by
  refine ⟨?_, ⟨withTerm .yudh .kvanip ⟨.rajan,.other,true,false⟩,rfl⟩,
    ⟨withTerm .krn .kvanip ⟨.rajan,.seventh,false,false⟩,rfl⟩⟩
  intro q
  simp [king, agentSuffix_iff, KingLaw, KvanipLaw, List.mem_map, and_assoc]

-- coverage: 3.2.96 | exactTogether | Kvanip for past yudh or kṛñ with saha, dispensing with objecthood.
-- reading: 3.2.96 | exactTogether | Kāśikā on the indeclinable saha as upapada | Root identity, time alternatives, candidate affix and analyzed upapadas | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactTogether : RuleExact "3.2.96" together TogetherLaw := by
  refine ⟨?_, ⟨withTerm .krn .kvanip ⟨.saha,.other,false,false⟩,rfl⟩,
    ⟨withTerm .jan .kvanip ⟨.saha,.other,false,false⟩,rfl⟩⟩
  intro q
  simp [together, agentSuffix_iff, TogetherLaw, KvanipLaw, List.mem_map]

def locative (q : Compound) :=
  agentSuffix q [.jan] .da ((q.terms.map Companion.ending).contains .seventh)

def source (q : Compound) := agentSuffix q [.jan] .da
  ((q.terms.filter fun c => !c.genus).map Companion.ending |>.contains .fifth)

def named (q : Compound) :=
  agentSuffix q [.jan] .da (q.name && !q.preverbs.isEmpty)

def follows (q : Compound) :=
  agentSuffix q [.jan] .da (q.preverbs.head? == some .anu && q.terms.any (·.object))

def JanLaw (q : Compound) := q.root = .jan ∧ Past q.time ∧ q.result = give .da
def PlaceLaw (q : Compound) := (∃ c ∈ q.terms, c.ending = .seventh) ∧ JanLaw q
def SourceLaw (q : Compound) :=
  (∃ c ∈ q.terms, c.genus = false ∧ c.ending = .fifth) ∧ JanLaw q
def NameLaw (q : Compound) := q.name = true ∧ q.preverbs ≠ [] ∧ JanLaw q
def AnuLaw (q : Compound) :=
  (∃ rest, q.preverbs = .anu :: rest) ∧ (∃ c ∈ q.terms, c.object = true) ∧ JanLaw q

private def born (e : Ending) (genus := false) :=
  withTerm .jan .da ⟨.other 1,e,false,genus⟩

-- coverage: 3.2.97 | exactPlace | Ḍa after past jan with a locative upapada.
-- reading: 3.2.97 | exactPlace | Kāśikā on saptamyanta without a restriction on jāti | Root identity, time alternatives, candidate affix and analyzed upapadas with pre-compound case | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactPlace : RuleExact "3.2.97" locative PlaceLaw := by
  refine ⟨?_, ⟨born .seventh true,rfl⟩, ⟨born .fifth,rfl⟩⟩
  intro q
  simp [locative, agentSuffix_iff, PlaceLaw, JanLaw, List.mem_map]

-- coverage: 3.2.98 | exactSource | Ḍa after past jan with an ablative upapada that does not denote a genus.
-- reading: 3.2.98 | exactSource | Kāśikā on jāti exclusion on the same ablative word | Root identity, time alternatives, candidate affix and analyzed upapadas with case and jāti sense | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactSource : RuleExact "3.2.98" source SourceLaw := by
  refine ⟨?_, ⟨born .fifth,rfl⟩, ⟨born .fifth true,rfl⟩⟩
  intro q
  simp [source, agentSuffix_iff, SourceLaw, JanLaw, List.mem_map, and_assoc]

-- coverage: 3.2.99 | exactName | Ḍa after past jan with an upasarga in the formation of a name.
-- reading: 3.2.99 | exactName | Kāśikā on saṃjñā qualifying the whole formation | Root, dates, ordered upasargas, naming intention and candidate affix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactName : RuleExact "3.2.99" named NameLaw := by
  refine ⟨?_, ⟨{born .other with name := true, preverbs := [.other 5]},rfl⟩,
    ⟨{born .other with preverbs := [.other 5]},rfl⟩⟩
  intro q
  simp [named, agentSuffix_iff, NameLaw, JanLaw, and_assoc]

-- coverage: 3.2.100 | exactAnu | Ḍa after past anu-jan with an object upapada, without a naming restriction.
-- reading: 3.2.100 | exactAnu | Kāśikā on anupūrva and karmaṇi | Root identity, time alternatives, candidate affix and analyzed upapadas with objecthood and ordered upasargas | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactAnu : RuleExact "3.2.100" follows AnuLaw := by
  refine ⟨?_, ⟨{withTerm .jan .da ⟨.other 1,.other,true,false⟩ with preverbs := [.anu]},rfl⟩,
    ⟨{born .other with preverbs := [.anu]},rfl⟩⟩
  intro q
  cases h : q.preverbs <;>
    simp [follows, agentSuffix_iff, AnuLaw, JanLaw, h, List.any_eq_true, and_assoc]


/-!
### Past formations without an upapada

Niṣṭhā names the prospective suffixes of 1.1.26. Rule 3.2.102
licenses their introduction in the past before any further voice
restrictions. Independent suffixes can coexist, as illustrated by
jṝ with atṛn and with niṣṭhā. Vedic liṭ requires no special relation
between two verbs here.
-/
def pastSigns (q : Base) (g : Bool) (ss : List Sign) :=
  offer q (before q.time q.time.now && g) (ss.map give)

def nistha (q : Base) := pastSigns q true [.kta,.ktavatu]
def ritual (q : Base) := pastSigns q ([Root.sun,.yaj].contains q.root) [.ngvanip]
def aged (q : Base) := pastSigns q (q.root == .jr) [.atrn]
def vedicPerfect (q : Base) := pastSigns q (q.speech == .chandas) [.lit]

def NisthaLaw (q : Base) := Past q.time ∧ (q.result = give .kta ∨ q.result = give .ktavatu)
def RitualLaw (q : Base) :=
  Past q.time ∧ (q.root = .sun ∨ q.root = .yaj) ∧ q.result = give .ngvanip
def AgingLaw (q : Base) := Past q.time ∧ q.root = .jr ∧ q.result = give .atrn
def VedicLaw (q : Base) := Past q.time ∧ q.speech = .chandas ∧ q.result = give .lit

-- coverage: 3.2.102 | exactNistha | Both kta and ktavatu as prospective niṣṭhā suffixes in the past.
-- reading: 3.2.102 | exactNistha | Kāśikā on the pair of 1.1.26 before 3.4 role selection, excluding the additional vārttika on inception | Dhātu identity, time alternatives and proposed affix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactNistha : RuleExact "3.2.102" nistha NisthaLaw := by
  refine ⟨?_, ⟨atTime today .ktavatu,rfl⟩, ⟨atTime current .kta,rfl⟩⟩
  intro q
  simp [nistha, pastSigns, offer_iff, past_iff, NisthaLaw]

-- coverage: 3.2.103 | exactRitualRoots | Ṅvanip after past suñ or yaj.
-- reading: 3.2.103 | exactRitualRoots | Kāśikā reading su as sunoti, with no further ritual context required | Dhātu identity, time alternatives and proposed affix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactRitualRoots : RuleExact "3.2.103" ritual RitualLaw := by
  refine ⟨?_, ⟨{atTime today .ngvanip with root := .sun},rfl⟩,
    ⟨{atTime today .kvanip with root := .yaj},rfl⟩⟩
  intro q
  simp [ritual, pastSigns, offer_iff, past_iff, RitualLaw, and_assoc]

-- coverage: 3.2.104 | exactAged | Atṛn for the past of jṝ.
-- reading: 3.2.104 | exactAged | Kāśikā on jīryati and the independent retention of niṣṭhā under vāsarūpa | Dhātu identity, time alternatives and proposed affix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactAged : RuleExact "3.2.104" aged AgingLaw := by
  refine ⟨?_, ⟨{atTime yesterday .atrn with root := .jr},rfl⟩,
    ⟨{atTime current .atrn with root := .jr},rfl⟩⟩
  intro q
  simp [aged, pastSigns, offer_iff, past_iff, AgingLaw, and_assoc]

-- coverage: 3.2.105 | exactVedicPast | Liṭ in Vedic usage for any past, including today.
-- reading: 3.2.105 | exactVedicPast | Kāśikā on unrestricted past in contrast to the separate dhātu relation in 3.4.6 | Dhātu identity, time alternatives and proposed affix plus register | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactVedicPast : RuleExact "3.2.105" vedicPerfect VedicLaw := by
  refine ⟨?_, ⟨{atTime today .lit with speech := .chandas},rfl⟩, ⟨atTime today .lit,rfl⟩⟩
  intro q
  simp [vedicPerfect, pastSigns, offer_iff, past_iff, VedicLaw, and_assoc]

/-- These are local replacements before independent personal-ending
and pada restrictions. Nonapplication leaves the original liṭ in
place. Each rule contributes its own option. -/
structure Change where
  register : Register
  original : Sign
  afterStep : Sign

def vedicChoices (q : Change) (substitute : Sign) : List Sign :=
  match q.register, q.original with
  | .chandas, .lit => [substitute, .lit]
  | _, _ => []

def tries (s : Sign) (q : Change) := (vedicChoices q s).contains q.afterStep

def VedicSub (s : Sign) (q : Change) :=
  q.register = .chandas ∧ q.original = .lit ∧
    (q.afterStep = s ∨ q.afterStep = q.original)

theorem tries_iff (s : Sign) (q : Change) : tries s q ↔ VedicSub s q := by
  rcases q with ⟨r,p,t⟩
  cases r <;> cases p <;> simp [tries, vedicChoices, VedicSub]

-- coverage: 3.2.106 | exactKanac | Optional kānac substitution for Vedic liṭ, including parokṣa liṭ.
-- reading: 3.2.106 | exactKanac | Kāśikā on liṭ-mātra in the sense of every liṭ, before independent pada controls | Register, input affix from any licensing rule and proposed affix after this step | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactKanac : RuleExact "3.2.106" (tries .kanac) (VedicSub .kanac) := by
  exact ⟨tries_iff _, ⟨⟨.chandas,.lit,.kanac⟩,rfl⟩, ⟨⟨.chandas,.lan,.kanac⟩,rfl⟩⟩

-- coverage: 3.2.107 | exactKvasu | Optional kvasu substitution for Vedic liṭ.
-- reading: 3.2.107 | exactKvasu | Kāśikā on continuation of vā and chandas, before independent pada controls and the ordinary extension of 108 | Register, input affix from any licensing rule and proposed affix after this step | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactKvasu : RuleExact "3.2.107" (tries .kvasu) (VedicSub .kvasu) := by
  exact ⟨tries_iff _, ⟨⟨.chandas,.lit,.kvasu⟩,rfl⟩, ⟨⟨.bhasa,.lit,.kvasu⟩,rfl⟩⟩

/-- Affix identity controls the name even with a future source. -/
def sat (s : Sign) := [Sign.shatr,.shanac].contains s

inductive SatLaw : Sign → Prop where
  | first : SatLaw .shatr
  | second : SatLaw .shanac

-- coverage: 3.2.127 | exactSat | Exactly śatṛ and śānac receive the name sat whatever their origin.
-- reading: 3.2.127 | exactSat | Kāśikā on tau removing the contextual restrictions | Full affix identity, distinguishing similar-sounding affixes | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactSat : RuleExact "3.2.127" sat SatLaw := by
  refine ⟨?_, ⟨.shanac,rfl⟩, ⟨.kanac,rfl⟩⟩
  intro s
  constructor
  · simp only [sat, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl)
    · exact .first
    · exact .second
  · intro h
    cases h <;> rfl


end Panini.Certified.Tense
