import Panini.RuleExact

/-!
# Future actions, temporal transfers and connected predicates

The base text is the pinned Aṣṭādhyāyī. The principal sources are
[Kāśikā III.3](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/),
[Padamañjarī III.3](https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/तृतीयः_पादः)
and [Kāśikā III.4](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/).

The question is what the particular rule does at its own step.
A grant appends an actual marked affix to the analyzed verbal base.
A prohibition vetoes a specific proposal. A transfer changes the
temporal heading under which to seek affixes. Passing leaves all the
ordinary options intact without claiming that every imaginable suffix
is available. We test the distinct operations on the same verbal
material. Particular prescriptions can change the results of more
general ones. This file does not implement the entire competition
among affixes, personal endings or the subsequent phonology.

Grammatical features below describe the denoted event and its
dependencies. Lists of related words include the words linked to
this very predicate, before sandhi. A word elsewhere in a sentence
is insufficient. Lexemes are normalized with their senses and
morphological analyses. Time refers to what is conveyed by the
verb itself. An inference from a separate adverb need not be encoded
as part of this time specification, as Padamañjarī on 3.3.5 notes.
-/
namespace Panini.Certified.FutureActions

/-- Inclusive bounds on the times entertained. An absent upper bound
is open. More than one component permits, for example, today or
tomorrow, without forcing an interval between the two events. -/
structure Span where
  first : Nat
  duration : Option Nat := some 0

def finish (s : Span) := s.duration.map (s.first + ·)

structure Clock where
  now : Nat
  dawn : Nat
  lastToday : Nat
  initial : Span
  more : List Span := []
  extraTicks : Nat := 0

def times (c : Clock) := c.initial :: c.more
def after (c : Clock) (m : Nat) := (times c).all fun s => decide (m < s.first)

def Future (c : Clock) := ∀ s ∈ times c, c.now < s.first
def future (c : Clock) := after c c.now

def Past (c : Clock) := ∀ s ∈ times c, ∃ n, finish s = some n ∧ n < c.now
def past (c : Clock) :=
  (times c).all fun s => (finish s).any (· < c.now)

/-- One muhūrta has extraTicks + 1 ticks. -/
def delayed (c : Clock) := after c (c.now + (c.extraTicks + 1))
def Delayed (c : Clock) :=
  ∀ s ∈ times c, ∃ n, s.first = c.now + (c.extraTicks + 1) + (n + 1)

def laterDay (c : Clock) := after c (max c.now c.lastToday)
def LaterDay (c : Clock) :=
  Future c ∧ ∀ s ∈ times c, c.lastToday < s.first

def earlierDay (c : Clock) :=
  (times c).all fun s => (finish s).any (· < min c.dawn c.now)
def EarlierDay (c : Clock) :=
  Past c ∧ ∀ s ∈ times c, ∀ n, finish s = some n → n < c.dawn

theorem future_iff (c : Clock) : future c = true ↔ Future c := by
  simp [future,after,Future,List.all_eq_true]

theorem past_iff (c : Clock) : past c = true ↔ Past c := by
  simp only [past,Past,List.all_eq_true]
  apply forall_congr'
  intro s
  cases finish s <;> simp

theorem delayed_iff (c : Clock) : delayed c = true ↔ Delayed c := by
  simp only [delayed,after,Delayed,List.all_eq_true,decide_eq_true_eq]
  apply forall_congr'
  intro s
  apply forall_congr'
  intro _
  constructor
  · intro h
    exact ⟨s.first - (c.now + (c.extraTicks + 1)) - 1,by omega⟩
  · rintro ⟨n,e⟩
    omega

theorem delayed_future {c : Clock} (h : Delayed c) : Future c := by
  intro s hs
  obtain ⟨n,e⟩ := h s hs
  omega

theorem later_iff (c : Clock) : laterDay c = true ↔ LaterDay c := by
  have h (s : Span) : max c.now c.lastToday < s.first ↔ c.now < s.first ∧ c.lastToday < s.first := by omega
  simp [laterDay,after,LaterDay,Future,List.all_eq_true,h,forall_and]

theorem earlier_iff (c : Clock) : earlierDay c = true ↔ EarlierDay c := by
  simp only [earlierDay,EarlierDay,Past,List.all_eq_true]
  constructor
  · intro h
    constructor
    · intro s hs
      specialize h s hs
      cases e : finish s <;> simp [e] at h ⊢
      omega
    · intro s hs n e
      specialize h s hs
      simp [e] at h
      omega
  · rintro ⟨p,d⟩ s hs
    obtain ⟨n,e,h⟩ := p s hs
    have := d s hs n e
    simp [e]
    omega

private def soon : Clock := ⟨10,2,20,⟨11,some 0⟩,[],1⟩
private def nextDay : Clock := {soon with initial := ⟨22,some 0⟩}
private def yesterday : Clock := {soon with initial := ⟨1,some 0⟩}
private def mixed : Clock := {nextDay with more := [soon.initial]}

theorem timing :
    future mixed = true ∧ laterDay mixed = false ∧ laterDay nextDay = true ∧
    delayed {soon with initial := ⟨12,some 0⟩} = false ∧
    delayed {soon with initial := ⟨13,some 0⟩} = true ∧
    earlierDay yesterday = true := by decide

/-- Each host includes its occurrence number, hence also distinguishes
repetitions of one dhātu and instances governed by different words. -/
structure Host where
  base : String
  token : Nat
  deriving DecidableEq

inductive Act where
  | grant (marked : String)
  | replace (was now : String)
  | veto (marked : String)
  | asPresent | asGeneralPast | pass
  | follow (verb : String)
  | lot (ending : String) (copies : Nat)
  deriving DecidableEq

structure Product where
  host : Host
  op : Act
  deriving DecidableEq

structure Query (α : Type) where
  source : Host
  info : α
  proposed : Product

variable {α : Type}

/-- Generate results on this host, then test the entire proposed output. -/
def check (f : Host → α → List Act) (q : Query α) : Bool :=
  decide (q.proposed ∈ (f q.source q.info).map (Product.mk q.source))

def fixed (q : Query α) := q.proposed.host = q.source
def test (b : Bool) (xs : List Act) := if b then xs else []

theorem check_iff (f : Host → α → List Act) (q : Query α) :
    check f q = true ↔ fixed q ∧ q.proposed.op ∈ f q.source q.info := by
  rcases q with ⟨s,x,⟨t,a⟩⟩
  simp [check,fixed]
  exact ⟨fun h => ⟨h.2.symm,h.1⟩, fun h => ⟨h.2,h.1.symm⟩⟩

theorem test_iff (b : Bool) (xs : List Act) (a : Act) :
    a ∈ test b xs ↔ b = true ∧ a ∈ xs := by
  cases b <;> simp [test]

private def root : Host := ⟨"kṛ",1⟩
private def sample (x : α) (a : Act) : Query α := ⟨root,x,⟨root,a⟩⟩

/-- Particle analyses distinguish the certainty readings of yāvat and
purā in Padamañjarī on 3.3.4, the other named particles, and declined
homophones. For 3.3.5–9 the new upapada or qualification takes the
place of the earlier pair. We follow the Kāśikā's explicit derivations
without yāvat or purā, even though the pinned anuvṛtti field repeats
that pair. Similarly the text's utāpyos in 141 marks a boundary and
does not add an uta requirement in 142. -/
inductive Word where
  | certainty (lemma : String)
  | particle (lemma : String)
  | declined (stem : String)
  | other (lemma : String)
  deriving DecidableEq

/-- Dependency labels distinguish the sign of an instruction from its
content. The speaker may indicate a benefit from the object sought
by a supplicant, as in the food and heaven example on 3.3.7. -/
inductive Link where
  | seeks (thing : Nat)
  | benefitFrom (thing : Nat)
  | signalsImperative (otherPredicate : Nat)
  | governedByImperative (otherPredicate : Nat)
  | other
  deriving DecidableEq

structure Context where
  whenAt : Clock
  words : List Word := []
  links : List Link := []

def yavat (_ : Host) (c : Context) :=
  test (future c.whenAt && c.words.any fun w =>
    w == .certainty "yāvat" || w == .certainty "purā") [.grant "laṭ"]

def Yavat (q : Query Context) :=
  fixed q ∧ Future q.info.whenAt ∧
    (.certainty "yāvat" ∈ q.info.words ∨ .certainty "purā" ∈ q.info.words) ∧
    q.proposed.op = .grant "laṭ"

theorem anyTwo {β : Type} [DecidableEq β] (xs : List β) (a b : β) :
    (xs.any fun w => w == a || w == b) = true ↔ a ∈ xs ∨ b ∈ xs := by
  simp [List.any_eq_true,or_and_right,and_or_left,exists_or]

-- coverage: 3.3.4 | exactYavat | A future verb gets laṭ with either yāvat or purā as particle
-- reading: 3.3.4 | exactYavat | Kāśikā distinguishes a measure and an instrumental nominal from the two particles read as indicating certainty in Padamañjarī | Verbal time and the lexical analysis of connected upapadas | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/तृतीयः_पादः
theorem exactYavat : RuleExact "3.3.4" (check yavat) Yavat := by
  refine ⟨?_, ⟨sample ⟨soon,[.certainty "purā"],[]⟩ (.grant "laṭ"), by decide⟩,
    ⟨sample ⟨soon,[.declined "pur"],[]⟩ (.grant "laṭ"), by decide⟩⟩
  intro q
  simp only [check_iff,yavat,test_iff,Bool.and_eq_true,anyTwo,future_iff]
  simp [Yavat,and_assoc]

def optionalLat := [Act.grant "laṭ", .pass]
def LatOrOrdinary (q : Query α) :=
  q.proposed.op = .grant "laṭ" ∨ q.proposed.op = .pass

def kada (_ : Host) (c : Context) :=
  test (future c.whenAt && c.words.any fun w =>
    w == .particle "kadā" || w == .particle "karhi") optionalLat

def Kada (q : Query Context) :=
  fixed q ∧ Future q.info.whenAt ∧
    (.particle "kadā" ∈ q.info.words ∨ .particle "karhi" ∈ q.info.words) ∧
    LatOrOrdinary q

-- coverage: 3.3.5 | exactKada | Either future interrogative adverb adds laṭ without removing regular futures
-- reading: 3.3.5 | exactKada | Kāśikā exemplifies both ordinary futures where available, modeled by passage to the normal rules | Verbal time and attached particles | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactKada : RuleExact "3.3.5" (check kada) Kada := by
  refine ⟨?_, ⟨sample ⟨nextDay,[.particle "karhi"],[]⟩ .pass, by decide⟩,
    ⟨sample ⟨yesterday,[.particle "kadā"],[]⟩ (.grant "laṭ"), by decide⟩⟩
  intro q
  simp only [check_iff,kada,test_iff,Bool.and_eq_true,anyTwo,future_iff]
  simp [Kada,optionalLat,LatOrOrdinary,and_assoc]

def sought (c : Context) := c.links.filterMap fun
  | .seeks t => some t
  | _ => none

def desires (_ : Host) (c : Context) :=
  test (future c.whenAt && !(sought c).isEmpty &&
    [Word.declined "kim",.declined "katara",.declined "katama"].any
      (fun w => c.words.contains w)) optionalLat

def Desires (q : Query Context) :=
  fixed q ∧ Future q.info.whenAt ∧ (∃ t, .seeks t ∈ q.info.links) ∧
    (.declined "kim" ∈ q.info.words ∨ .declined "katara" ∈ q.info.words ∨
      .declined "katama" ∈ q.info.words) ∧ LatOrOrdinary q

theorem sought_mem (c : Context) (t : Nat) : t ∈ sought c ↔ Link.seeks t ∈ c.links := by
    simp only [sought,List.mem_filterMap]
    constructor
    · rintro ⟨l,hl,e⟩
      cases l <;> simp at e
      subst t
      assumption
    · intro h
      exact ⟨_,h,rfl⟩

theorem seeking (c : Context) : (sought c).isEmpty = false ↔ ∃ t, .seeks t ∈ c.links := by
  have h := sought_mem c
  cases e : sought c with
  | nil =>
    simp [← h,e]
  | cons t ts =>
    exact iff_of_true rfl ⟨t,(h t).mp (by simp [e])⟩

-- coverage: 3.3.6 | exactDesires | Declined kim, katara or katama with desire to obtain something permits future laṭ
-- reading: 3.3.6 | exactDesires | Kāśikā enumerates the two derivative interrogatives alongside inflected kim and carries vibhāṣā | Connected declined lexemes, acquisition intent and verbal time | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactDesires : RuleExact "3.3.6" (check desires) Desires := by
  refine ⟨?_, ⟨sample ⟨soon,[.declined "katara"],[.seeks 4]⟩ (.grant "laṭ"), by decide⟩,
    ⟨sample ⟨soon,[.declined "kīdṛśa"],[.seeks 4]⟩ (.grant "laṭ"), by decide⟩⟩
  intro q
  have hs := seeking q.info
  simp at hs
  simp [check_iff,desires,test_iff,hs,future_iff,Desires,optionalLat,LatOrOrdinary,and_assoc]

def benefits (_ : Host) (c : Context) :=
  test (future c.whenAt && (sought c).any fun t =>
    c.links.contains (.benefitFrom t)) optionalLat

def Benefits (q : Query Context) :=
  fixed q ∧ Future q.info.whenAt ∧
    (∃ t, .seeks t ∈ q.info.links ∧ .benefitFrom t ∈ q.info.links) ∧
    LatOrOrdinary q

-- coverage: 3.3.7 | exactBenefits | A benefit arising from the very object sought permits future laṭ independently of an interrogative
-- reading: 3.3.7 | exactBenefits | Kāśikā and Padamañjarī link the benefit to what is sought, as heaven through the food requested | Word-linked object identifiers, represented causal advantage and time | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactBenefits : RuleExact "3.3.7" (check benefits) Benefits := by
  refine ⟨?_, ⟨sample ⟨soon,[],[.seeks 3,.benefitFrom 3]⟩ .pass, by decide⟩,
    ⟨sample ⟨soon,[],[.seeks 3,.benefitFrom 4]⟩ (.grant "laṭ"), by decide⟩⟩
  intro q
  simp [check_iff,benefits,test_iff,sought_mem,future_iff,Benefits,optionalLat,LatOrOrdinary,and_assoc]

def signal (s : Host) (c : Context) :=
  c.links.any fun
    | .signalsImperative t => t != s.token
    | _ => false

def Signal (s : Host) (c : Context) :=
  ∃ t, t ≠ s.token ∧ Link.signalsImperative t ∈ c.links

theorem signal_iff (s : Host) (c : Context) : signal s c = true ↔ Signal s c := by
  simp only [signal,List.any_eq_true,Signal]
  constructor
  · rintro ⟨l,hl,e⟩
    cases l <;> simp at e
    exact ⟨_,e,hl⟩
  · rintro ⟨t,ne,h⟩
    exact ⟨_,h,by simp [ne]⟩

def indication (s : Host) (c : Context) :=
  test (future c.whenAt && signal s c) optionalLat

def Indication (q : Query Context) :=
  fixed q ∧ Future q.info.whenAt ∧ Signal q.source q.info ∧ LatOrOrdinary q

-- coverage: 3.3.8 | exactIndication | Future laṭ optionally marks the condition prompting a separate imperative meaning
-- reading: 3.3.8 | exactIndication | Kāśikā assigns the marked predicate to the teacher’s arrival in the example, excluding the directed study | Direction of the dependency on a loṭ sense, predicate occurrences and time | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactIndication : RuleExact "3.3.8" (check indication) Indication := by
  refine ⟨?_, ⟨sample ⟨soon,[],[.signalsImperative 5]⟩ (.grant "laṭ"), by decide⟩,
    ⟨sample ⟨soon,[],[.governedByImperative 5]⟩ (.grant "laṭ"), by decide⟩⟩
  intro q
  simp [check_iff,indication,test_iff,signal_iff,future_iff,Indication,optionalLat,LatOrOrdinary,and_assoc,- List.any_eq_true]

def laterSignal (s : Host) (c : Context) :=
  test (delayed c.whenAt && signal s c) (.grant "liṅ" :: optionalLat)

def LaterSignal (q : Query Context) :=
  fixed q ∧ Future q.info.whenAt ∧ Delayed q.info.whenAt ∧
  Signal q.source q.info ∧ (q.proposed.op = .grant "liṅ" ∨ LatOrOrdinary q)

-- coverage: 3.3.9 | exactLaterSignal | Beyond one muhūrta the same condition also allows liṅ beside laṭ and the ordinary futures
-- reading: 3.3.9 | exactLaterSignal | Kāśikā retains futurity, the sign of a loṭ meaning, ca and vibhāṣā | Linked instruction, times of the sign and the length of a muhūrta | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactLaterSignal : RuleExact "3.3.9" (check laterSignal) LaterSignal := by
  refine ⟨?_, ⟨sample ⟨nextDay,[],[.signalsImperative 5]⟩ (.grant "liṅ"), by decide⟩,
    ⟨sample ⟨soon,[],[.signalsImperative 5]⟩ (.grant "liṅ"), by decide⟩⟩
  intro q
  simp [check_iff,laterSignal,test_iff,signal_iff,delayed_iff,LaterSignal,optionalLat,LatOrOrdinary,and_assoc]
  exact fun _ d _ _ => delayed_future d

/-! ## The purpose construction

The normal suffix analyses are the prior outputs, before the
intervention of a purpose, a directive or an evaluation. They
retain their own derivational meaning as well as the exact base.
The analysis under the bhāva heading includes lexical and prefix
conditions. Kṛtya analyses include their normal object or event
readings and independently licensed exceptions (including agent
readings of bhavya etc., mentioned by Kāśikā on 3.3.171). One may supply any number of such records, including
unrelated ones, and no conclusion about the new context. -/

inductive Kind where
  | actionNominal
  | krtyaAction
  | krtyaObject
  | krtyaExceptional
  | agent
  | other
  deriving DecidableEq

structure License where
  source : Host
  kind : Kind
  affix : String
  deriving DecidableEq

def grants (s : Host) (prior : List License) (ks : List Kind) :=
  (prior.filter (fun l => l.source == s && ks.contains l.kind)).map
    (fun l => Act.grant l.affix)

theorem grants_iff (a : Act) (s : Host) (prior : List License) (ks : List Kind) :
    a ∈ grants s prior ks ↔
    ∃ k ∈ ks, ∃ z, License.mk s k z ∈ prior ∧ a = .grant z := by
  simp only [grants,List.mem_map,List.mem_filter,Bool.and_eq_true,
    beq_iff_eq,List.contains_iff_mem]
  constructor
  · rintro ⟨⟨h,k,z⟩,⟨h₁,h₂,h₃⟩,rfl⟩
    change h = s at h₂
    subst h
    exact ⟨_,h₃,_,h₁,rfl⟩
  · rintro ⟨k,hk,z,hz,rfl⟩
    exact ⟨_,⟨hz,rfl,hk⟩,rfl⟩

inductive Thing where
  | action (event : Nat)
  | entity (item : Nat)
  deriving DecidableEq

structure Purpose where
  whenAt : Clock
  /-- Intentional ends only. Causal consequences can be recorded separately. -/
  ends : List (Thing × Nat) := []
  consequences : List (Nat × Nat) := []
  /-- Object with the predicate whose karman it is. -/
  objects : List (Nat × Nat) := []
  normal : List License := []

def goal (s : Host) (p : Purpose) :=
  future p.whenAt && p.ends.any fun
    | (.action e,t) => e != t && t == s.token
    | _ => false

def Goal (s : Host) (p : Purpose) :=
  Future p.whenAt ∧ ∃ e, e ≠ s.token ∧ (Thing.action e,s.token) ∈ p.ends

theorem goal_iff (s : Host) (p : Purpose) : goal s p = true ↔ Goal s p := by
  simp only [goal,Goal,Bool.and_eq_true,future_iff,List.any_eq_true]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨⟨e,t⟩,h,f⟩
    cases e <;> simp at f
    rw [f.2] at h
    exact ⟨_,by rw [← f.2]; exact f.1,h⟩
  · rintro ⟨e,ne,h⟩
    exact ⟨_,h,by simp [ne]⟩

inductive Target where
  | action | agent | other
  deriving DecidableEq

structure PurposeUse extends Purpose where
  sense : Target

def infinitive (s : Host) (p : PurposeUse) :=
  test (goal s p.toPurpose) (match p.sense with
    | .action => [.grant "tumun"]
    | .agent => [.grant "ṇvul"]
    | .other => [])

def Infinitive (q : Query PurposeUse) :=
  fixed q ∧ Goal q.source q.info.toPurpose ∧
    (q.info.sense = .action ∧ q.proposed.op = .grant "tumun" ∨
     q.info.sense = .agent ∧ q.proposed.op = .grant "ṇvul")

private def intended : Purpose :=
  {whenAt := soon, ends := [(.action 3,1)], objects := [(5,1)],
   normal := [⟨root,.actionNominal,"ghañ"⟩,⟨root,.agent,"tṛc"⟩]}

-- coverage: 3.3.10 | exactInfinitive | A future goal of another action licenses tumun for that action or ṇvul for its agent
-- reading: 3.3.10 | exactInfinitive | Kāśikā and Padamañjarī distinguish intentional action from a supportive entity or an accidental result, before 12 | Directed purpose links between referents, time and denotation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactInfinitive : RuleExact "3.3.10" (check infinitive) Infinitive := by
  refine ⟨?_, ⟨sample ⟨intended,.action⟩ (.grant "tumun"), by decide⟩,
    ⟨sample ⟨{intended with ends := [(.entity 3,1)], consequences := [(3,1)]},.agent⟩ (.grant "ṇvul"), by decide⟩⟩
  intro q
  cases h : q.info.sense <;> simp [check_iff,infinitive,test_iff,goal_iff,Infinitive,h]

def restored (s : Host) (p : Purpose) :=
  test (goal s p) (grants s p.normal [.actionNominal])

def Restored (q : Query Purpose) :=
  fixed q ∧ Goal q.source q.info ∧ ∃ z,
    ⟨q.source,.actionNominal,z⟩ ∈ q.info.normal ∧ q.proposed.op = .grant z

-- coverage: 3.3.11 | exactRestored | The purpose construction restores precisely the independently licensed bhāva nominals on that verb
-- reading: 3.3.11 | exactRestored | Kāśikā on vacana retaining each original base and qualification under 3.3.18 and following | Time, directed purpose links and the complete ordinary suffix analyses before competition with tumun | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactRestored : RuleExact "3.3.11" (check restored) Restored := by
  refine ⟨?_, ⟨sample intended (.grant "ghañ"), by decide⟩,
    ⟨sample intended (.grant "tṛc"), by decide⟩⟩
  intro q
  simp [check_iff,restored,test_iff,goal_iff,grants_iff,Restored]

def withObject (s : Host) (p : PurposeUse) :=
  test (goal s p.toPurpose && p.sense == .agent &&
    (p.objects.map Prod.snd).contains s.token) [.grant "aṇ"]

def WithObject (q : Query PurposeUse) :=
  fixed q ∧ Goal q.source q.info.toPurpose ∧ q.info.sense = .agent ∧
    (∃ obj, (obj,q.source.token) ∈ q.info.objects) ∧ q.proposed.op = .grant "aṇ"

theorem hasObject (s : Host) (p : Purpose) :
    (p.objects.map Prod.snd).contains s.token = true ↔
    ∃ obj, (obj,s.token) ∈ p.objects := by
  simp [List.mem_map]

-- coverage: 3.3.12 | exactWithObject | Object and purposive action together grant agent aṇ even where the ordinary object rule has exceptions
-- reading: 3.3.12 | exactWithObject | Kāśikā on ca requiring both upapadas and on the new grant extending to the domain of ka | Time, goal links, actual object dependencies and intended denotation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactWithObject : RuleExact "3.3.12" (check withObject) WithObject := by
  refine ⟨?_, ⟨sample ⟨intended,.agent⟩ (.grant "aṇ"), by decide⟩,
    ⟨sample ⟨{intended with objects := [(5,3)]},.agent⟩ (.grant "aṇ"), by decide⟩⟩
  intro q
  simp only [check_iff,withObject,test_iff,Bool.and_eq_true,goal_iff,hasObject,beq_iff_eq]
  simp [WithObject,and_assoc]

def generalFuture (_ : Host) (c : Clock) := test (future c) [.grant "lṛṭ"]
def GeneralFuture (q : Query Clock) :=
  fixed q ∧ Future q.info ∧ q.proposed.op = .grant "lṛṭ"

-- coverage: 3.3.13 | exactGeneralFuture | Lṛṭ is granted throughout the future including purposive contexts
-- reading: 3.3.13 | exactGeneralFuture | Kāśikā combines śeṣa with the preceding domain by ca, prior to the special day rule | The verbal host and its temporal range, unrestricted as to purpose | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactGeneralFuture : RuleExact "3.3.13" (check generalFuture) GeneralFuture := by
  refine ⟨?_, ⟨sample mixed (.grant "lṛṭ"), by decide⟩,
    ⟨sample yesterday (.grant "lṛṭ"), by decide⟩⟩
  intro q
  simp [check_iff,generalFuture,test_iff,future_iff,GeneralFuture]

/-- Following the Padamañjarī's explanation of ādi on 3.3.14.
Cases belong to the co-referential nominals. The two replacements
are generated before independent pada controls (1.3 and 3.4). -/
inductive Vibhakti where
  | first | second | third | fourth | fifth | sixth | seventh
  deriving DecidableEq

inductive Use where
  | address | signOfAction | causeOfAction | beforeSuffix | beforeSecondMember | independent
  deriving DecidableEq

structure Participle where
  input : String
  coreferents : List Vibhakti := []
  uses : List Use := []

def compulsory (p : Participle) :=
  p.coreferents.any (· != .first) ||
    [Use.address,.signOfAction,.causeOfAction,.beforeSuffix,.beforeSecondMember].any
      (fun u => p.uses.contains u)

def futureSat (_ : Host) (p : Participle) :=
  test (p.input == "lṛṭ")
    ([Act.replace "lṛṭ" "śatṛ",.replace "lṛṭ" "śānac"] ++ test (!compulsory p) [.pass])

def FreeUse (p : Participle) :=
  (∀ k ∈ p.coreferents, k = .first) ∧
    .address ∉ p.uses ∧ .signOfAction ∉ p.uses ∧ .causeOfAction ∉ p.uses ∧
    .beforeSuffix ∉ p.uses ∧ .beforeSecondMember ∉ p.uses

def FutureSat (q : Query Participle) :=
  fixed q ∧ q.info.input = "lṛṭ" ∧
    (q.proposed.op = .replace "lṛṭ" "śatṛ" ∨ q.proposed.op = .replace "lṛṭ" "śānac" ∨
      FreeUse q.info ∧ q.proposed.op = .pass)

theorem free_iff (p : Participle) : (!compulsory p) = true ↔ FreeUse p := by
  simp [compulsory,FreeUse,List.any_eq_false]

-- coverage: 3.3.14 | exactFutureSat | Replace lṛṭ by sat, with retention possible outside the obligatory participial uses
-- reading: 3.3.14 | exactFutureSat | Kāśikā on regulated optionality with the Padamañjarī list of mandatory contexts, before pada selection | Existing affix, case of each co-referent, vocative, action relations and following morphology | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/तृतीयः_पादः
theorem exactFutureSat : RuleExact "3.3.14" (check futureSat) FutureSat := by
  refine ⟨?_, ⟨sample ⟨"lṛṭ",[.second],[]⟩ (.replace "lṛṭ" "śānac"), by decide⟩,
    ⟨sample ⟨"lṛṭ",[.first],[.causeOfAction]⟩ .pass, by decide⟩⟩
  intro q
  simp only [check_iff,futureSat,test_iff,List.mem_append,free_iff]
  simp [FutureSat,or_assoc]

def subsequentDay (_ : Host) (c : Clock) := test (laterDay c) [.grant "luṭ"]
def SubsequentDay (q : Query Clock) :=
  fixed q ∧ LaterDay q.info ∧ q.proposed.op = .grant "luṭ"

-- coverage: 3.3.15 | exactSubsequentDay | Luṭ has a future domain wholly beyond today, excluding mixed times
-- reading: 3.3.15 | exactSubsequentDay | Kāśikā on the bahuvrīhi excluding today-or-tomorrow. The separate lamentation supplement lies outside this rule | The verb’s temporal range and bounds of today, before the special prohibitions | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactSubsequentDay : RuleExact "3.3.15" (check subsequentDay) SubsequentDay := by
  refine ⟨?_, ⟨sample nextDay (.grant "luṭ"), by decide⟩,
    ⟨sample mixed (.grant "luṭ"), by decide⟩⟩
  intro q
  simp [check_iff,subsequentDay,test_iff,later_iff,SubsequentDay]

/-! ## Transfer, hope and prohibitions

A transfer changes the rule heading consulted on *the same verbal
occurrence*. Thus asPresent consults the present section starting at
3.2.123 with the old stem, prefixes and other restrictions intact.
asGeneralPast consults the ordinary bhūta provisions starting at 3.2.84,
without acquiring a particular past such as anadyatana or parokṣa. It
never supplies those extra conditions for laṅ or liṭ.
-/

structure Nearby where
  time : Clock
  /-- Discourse supplies the extent of the immediate neighborhood.
  There is no fixed muhūrta threshold in this rule. -/
  radius : Nat

def nearNow (_ : Host) (x : Nearby) :=
  test ((past x.time || future x.time) && (times x.time).all fun s =>
    decide (x.time.now ≤ s.first + x.radius) &&
    (finish s).any (· ≤ x.time.now + x.radius)) [.asPresent,.pass]

def NearNow (q : Query Nearby) :=
  fixed q ∧ (Past q.info.time ∨ Future q.info.time) ∧
    (∀ s ∈ times q.info.time, ∃ n, finish s = some n ∧
       q.info.time.now - s.first ≤ q.info.radius ∧ n - q.info.time.now ≤ q.info.radius) ∧
    (q.proposed.op = .asPresent ∨ q.proposed.op = .pass)

theorem near_iff (s : Span) (now r : Nat) :
    (decide (now ≤ s.first + r) && (finish s).any (· ≤ now + r)) = true ↔
    ∃ n, finish s = some n ∧ now - s.first ≤ r ∧ n - now ≤ r := by
  cases finish s <;> simp
  omega

-- coverage: 3.3.131 | exactNearNow | Immediate past or future admits transfer to the present heading as an alternative
-- reading: 3.3.131 | exactNearNow | Kāśikā extends the present domain from 3.2.123, retaining regular past or future prescriptions | Time range and the discourse extent of proximity to now | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactNearNow : RuleExact "3.3.131" (check nearNow) NearNow := by
  refine ⟨?_, ⟨sample ⟨soon,1⟩ .asPresent, by decide⟩,
    ⟨sample ⟨nextDay,1⟩ .asPresent, by decide⟩⟩
  intro q
  simp only [check_iff,nearNow,test_iff,Bool.and_eq_true,Bool.or_eq_true,
    past_iff,future_iff]
  simp only [List.all_eq_true,near_iff]
  simp [NearNow,and_assoc]

/-- The same desired outcome must be pleasing and still unattained.
An attached word may explicitly voice the hope for that outcome.
Rapidity is a lexical sense and thus admits synonyms. -/
inductive Expression where
  | speed (word : String)
  | hope (word : String) (outcome : Nat)
  | other (word : String)
  deriving DecidableEq

structure Wish where
  time : Clock
  wanted : List Nat
  pleasing : List Nat
  obtained : List Nat
  words : List Expression

def eligibleObjects (x : Wish) :=
  x.wanted.filter fun n => x.pleasing.contains n && !x.obtained.contains n

def HopeFor (x : Wish) (n : Nat) :=
  n ∈ x.wanted ∧ n ∈ x.pleasing ∧ n ∉ x.obtained

def Hope (x : Wish) := Future x.time ∧ ∃ t, HopeFor x t
def hopes (x : Wish) := future x.time && (eligibleObjects x).any (fun _ => true)

theorem object_iff (x : Wish) (t : Nat) : t ∈ eligibleObjects x ↔ HopeFor x t := by
  simp [eligibleObjects,HopeFor]

theorem hopes_iff (x : Wish) : hopes x = true ↔ Hope x := by
  simp only [hopes,Hope,Bool.and_eq_true,future_iff,List.any_eq_true,object_iff,and_true]

def transfer (_ : Host) (x : Wish) :=
  test (hopes x) [.asGeneralPast,.asPresent,.pass]

def Transfer (q : Query Wish) :=
  fixed q ∧ Hope q.info ∧
    (q.proposed.op = .asGeneralPast ∨ q.proposed.op = .asPresent ∨ q.proposed.op = .pass)

private def wish : Wish := ⟨nextDay,[3],[3],[],[.speed "āśu"]⟩

-- coverage: 3.3.132 | exactTransfer | Future hope additionally licenses the general past and present headings regardless of proximity
-- reading: 3.3.132 | exactTransfer | Kāśikā retains vā, drops proximity and explicitly excludes special past transfers to laṅ and liṭ | Future reference, desired objects, favorable status and actual attainment | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactTransfer : RuleExact "3.3.132" (check transfer) Transfer := by
  refine ⟨?_, ⟨sample wish .asGeneralPast, by decide⟩,
    ⟨sample {wish with obtained := [3]} .asPresent, by decide⟩⟩
  intro q
  simp [check_iff,transfer,test_iff,hopes_iff,Transfer]

def rapid (_ : Host) (x : Wish) :=
  test (hopes x && x.words.any fun
    | .speed _ => true
    | _ => false) [.grant "lṛṭ"]

def Rapid (q : Query Wish) :=
  fixed q ∧ Hope q.info ∧ (∃ w, .speed w ∈ q.info.words) ∧ q.proposed.op = .grant "lṛṭ"

theorem speed_iff (x : Wish) :
    (x.words.any fun | .speed _ => true | _ => false) = true ↔
    ∃ w, .speed w ∈ x.words := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨e,h,g⟩
    cases e <;> simp at g
    exact ⟨_,h⟩
  · rintro ⟨w,h⟩
    exact ⟨_,h,rfl⟩

-- coverage: 3.3.133 | exactRapid | A word expressing speed with this hope gives lṛṭ even for a later day
-- reading: 3.3.133 | exactRapid | Kāśikā takes vacana to include synonyms and overrides both 132 and the later-day grant before 134 | Attached lexical senses and analysis of future hope | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactRapid : RuleExact "3.3.133" (check rapid) Rapid := by
  refine ⟨?_, ⟨sample wish (.grant "lṛṭ"), by decide⟩,
    ⟨sample wish (.grant "luṭ"), by decide⟩⟩
  intro q
  simp only [check_iff,rapid,test_iff,Bool.and_eq_true,hopes_iff,speed_iff]
  simp [Rapid,and_assoc]

def voiced (_ : Host) (x : Wish) :=
  test (future x.time && x.words.any fun
    | .hope _ t => (eligibleObjects x).contains t
    | _ => false) [.grant "liṅ"]

def Voiced (q : Query Wish) :=
  fixed q ∧ Future q.info.time ∧
    (∃ t, HopeFor q.info t ∧ ∃ w, .hope w t ∈ q.info.words) ∧
    q.proposed.op = .grant "liṅ"

theorem verbal_iff (x : Wish) :
    (x.words.any fun
      | .hope _ t => (eligibleObjects x).contains t
      | _ => false) = true ↔
    ∃ t, HopeFor x t ∧ ∃ w, .hope w t ∈ x.words := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨e,h,g⟩
    cases e <;> simp [object_iff] at g
    exact ⟨_,g,_,h⟩
  · rintro ⟨t,ht,w,h⟩
    exact ⟨_,h,by simp [object_iff,ht]⟩

-- coverage: 3.3.134 | exactVoiced | An explicit expression of the hope requires liṅ even alongside a term for speed
-- reading: 3.3.134 | exactVoiced | Kāśikā on āśaṃse with or without kṣipram, superseding 132 and the rapidity prescription | Attached words with their semantic referents and desired future acquisition | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactVoiced : RuleExact "3.3.134" (check voiced) Voiced := by
  refine ⟨?_, ⟨sample {wish with words := .hope "āśaṃse" 3 :: wish.words} (.grant "liṅ"), by decide⟩,
    ⟨sample {wish with words := [.hope "āśaṃse" 8]} (.grant "liṅ"), by decide⟩⟩
  intro q
  simp only [check_iff,voiced,test_iff,Bool.and_eq_true,future_iff,verbal_iff]
  simp [Voiced,and_assoc]

/-- 3.3.135 is a prohibition only. Nyāsa explains why luṅ and lṛṭ
are subsequently obtained from their own rules. Calendar identifiers
name recurrent kinds (for example, full moons), not individual dates. -/
inductive Performance where
  | continuous | sporadic | single
  deriving DecidableEq

structure Series where
  time : Clock
  performance : Performance
  dateKind : Option Nat
  intervening : List Nat

def continuity (_ : Host) (x : Series) :=
  test (x.performance == .continuous || x.dateKind.any fun k =>
    !x.intervening.contains k)
      (test (earlierDay x.time) [.veto "laṅ"] ++
       test (laterDay x.time) [.veto "luṭ"])

def Continuity (q : Query Series) :=
  fixed q ∧
   (q.info.performance = .continuous ∨
     ∃ k, q.info.dateKind = some k ∧ k ∉ q.info.intervening) ∧
   (EarlierDay q.info.time ∧ q.proposed.op = .veto "laṅ" ∨
    LaterDay q.info.time ∧ q.proposed.op = .veto "luṭ")

-- coverage: 3.3.135 | exactContinuity | Continuous performance or the nearest period of its kind bars the corresponding non-today tense
-- reading: 3.3.135 | exactContinuity | Kāśikā and Nyāsa distinguish a like intervening period from mere temporal distance and bar laṅ or luṭ as appropriate | Calendar distinctions expressed, intervening kinds, aspect of performance and time | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactContinuity : RuleExact "3.3.135" (check continuity) Continuity := by
  refine ⟨?_, ⟨sample ⟨yesterday,.single,some 7,[2,1]⟩ (.veto "laṅ"), by decide⟩,
    ⟨sample ⟨nextDay,.single,some 7,[7,1]⟩ (.veto "luṭ"), by decide⟩⟩
  intro q
  cases h : q.info.dateKind <;>
    simp [check_iff,continuity,test_iff,earlier_iff,later_iff,Continuity,h]

/-- Inputs describe the utterance. A bounded interval has an expressed
outer limit, distinct from the divider. Both inclusive and exclusive
limits qualify. Side describes the predicate's location relative to
that divider. The unit classifications are those *expressed*, so a
month is not counted as "thirty nights" merely because they coincide. -/
inductive Bound where
  | unexpressed | inclusive | exclusive
  deriving DecidableEq

inductive Side where
  | nearer | farther | undivided | across
  deriving DecidableEq

inductive Measure where
  | day | night | dayNight | other
  deriving DecidableEq

inductive Division where
  | spatial
  | temporal (whole part : Measure)
  | other
  deriving DecidableEq

structure Partition where
  time : Clock
  outer : Bound
  location : Side
  axis : Division

def bounded (x : Partition) :=
  laterDay x.time && x.outer != .unexpressed

def Bounded (x : Partition) :=
  LaterDay x.time ∧ (x.outer = .exclusive ∨ x.outer = .inclusive)

theorem bounded_iff (x : Partition) : bounded x = true ↔ Bounded x := by
  cases h : x.outer <;> simp [bounded,later_iff,Bounded,h]

def route (_ : Host) (x : Partition) :=
  test (bounded x && x.axis == .spatial && x.location == .nearer) [.veto "luṭ"]

def Route (q : Query Partition) :=
  fixed q ∧ Bounded q.info ∧ q.info.axis = .spatial ∧
    q.info.location = .nearer ∧ q.proposed.op = .veto "luṭ"

-- coverage: 3.3.136 | exactRoute | In the nearer portion of an explicitly bounded spatial division block future luṭ
-- reading: 3.3.136 | exactRoute | Kāśikā on the spatial scope with Nyāsa including inclusive limits, independently of continuity and proximity | Verbal time, expressed outer limit and location relative to an internal division | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactRoute : RuleExact "3.3.136" (check route) Route := by
  refine ⟨?_, ⟨sample ⟨nextDay,.exclusive,.nearer,.spatial⟩ (.veto "luṭ"), by decide⟩,
    ⟨sample ⟨nextDay,.unexpressed,.nearer,.spatial⟩ (.veto "luṭ"), by decide⟩⟩
  intro q
  simp [check_iff,route,test_iff,bounded_iff,Route,and_assoc]

def unitFree (u : Measure) :=
  ![Measure.day,.night,.dayNight].contains u

def timeDivision (x : Partition) :=
  bounded x && (match x.axis with
    | .temporal a b => unitFree a && unitFree b
    | _ => false)

def TimeDivision (x : Partition) :=
  Bounded x ∧ x.axis = .temporal .other .other

theorem timeDivision_iff (x : Partition) : timeDivision x = true ↔ TimeDivision x := by
  cases h : x.axis with
  | temporal a b =>
    cases a <;> cases b <;> simp [timeDivision,bounded_iff,h,unitFree,TimeDivision]
  | _ => simp [timeDivision,h,TimeDivision]

def nearer (_ : Host) (x : Partition) :=
  test (timeDivision x && x.location == .nearer) [.veto "luṭ"]

def Nearer (q : Query Partition) :=
  fixed q ∧ TimeDivision q.info ∧ q.info.location = .nearer ∧ q.proposed.op = .veto "luṭ"

-- coverage: 3.3.137 | exactNearer | The same prohibition covers the earlier temporal division unless day or night units enter on either side
-- reading: 3.3.137 | exactNearer | Kāśikā excludes all three combinations with ahorātra involvement, including just the part or just the whole | Time, expressed outer limit, location and measures of the whole and part | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactNearer : RuleExact "3.3.137" (check nearer) Nearer := by
  refine ⟨?_, ⟨sample ⟨nextDay,.inclusive,.nearer,.temporal .other .other⟩ (.veto "luṭ"), by decide⟩,
    ⟨sample ⟨nextDay,.inclusive,.nearer,.temporal .other .night⟩ (.veto "luṭ"), by decide⟩⟩
  intro q
  simp [check_iff,nearer,test_iff,timeDivision_iff,Nearer,and_assoc]

def farther (_ : Host) (x : Partition) :=
  test (timeDivision x && x.location == .farther) [.veto "luṭ",.pass]

def Farther (q : Query Partition) :=
  fixed q ∧ TimeDivision q.info ∧ q.info.location = .farther ∧
    (q.proposed.op = .veto "luṭ" ∨ q.proposed.op = .pass)

-- coverage: 3.3.138 | exactFarther | The later temporal division allows either a veto of luṭ or its normal operation
-- reading: 3.3.138 | exactFarther | Kāśikā keeps the expressed boundary and both ahorātra exclusions, replacing avara alone by para | Time, expressed outer limit, location and measures of whole and part | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactFarther : RuleExact "3.3.138" (check farther) Farther := by
  refine ⟨?_, ⟨sample ⟨nextDay,.inclusive,.farther,.temporal .other .other⟩ .pass, by decide⟩,
    ⟨sample ⟨nextDay,.inclusive,.farther,.spatial⟩ (.veto "luṭ"), by decide⟩⟩
  intro q
  simp [check_iff,farther,test_iff,timeDivision_iff,Farther,and_assoc]

theorem calendar_contrasts :
    let x : Partition := ⟨nextDay,.inclusive,.farther,.temporal .other .other⟩
    check farther (sample x (.veto "luṭ")) = true ∧
    check farther (sample {x with axis := .temporal .dayNight .other} .pass) = false ∧
    check farther (sample {x with axis := .temporal .night .night} .pass) = false ∧
    check continuity (sample ⟨nextDay,.continuous,none,[]⟩ (.veto "luṭ")) = true ∧
    check continuity (sample ⟨yesterday,.continuous,none,[]⟩ (.veto "luṭ")) = false :=
  by decide

/-! ## Nonrealization

A Ground is an independent prescription in III.3 with its ordinary
outputs, *before* asking about any impediment. It can have several
outputs, as in 143 and 144. A past branch left in force by vā keeps
that entire prescription. A prescription leaving only lṛṭ, e.g. 146
or 151, supplies no liṅ ground. The number is that of the ordinary
source, never that of the conditional rule under test.

For 139 we follow the broad interpretation of liṅ-nimitta, including
āśaṃsā-vacana. The narrower alternative reported in the commentaries
[at 139](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.139.htm)
only takes grounds in the later section. -/

structure Ground where
  number : Nat
  proposals : List Product

def suppliesLing (s : Host) (g : Ground) :=
  g.proposals.any fun p => p.host == s && p.op == .grant "liṅ"

def Ling (s : Host) (g : Ground) :=
  Product.mk s (.grant "liṅ") ∈ g.proposals

theorem ling_iff (s : Host) (g : Ground) : suppliesLing s g = true ↔ Ling s g := by
  simp only [suppliesLing,Ling,List.any_eq_true,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨⟨h,a⟩,mem,he,ae⟩
    change h = s at he
    change a = .grant "liṅ" at ae
    exact he ▸ ae ▸ mem
  · intro h
    exact ⟨_,h,rfl,rfl⟩

structure Interrupted where
  time : Clock
  ordinary : Ground
  /-- Causal links from an impediment to an event whose realization
  it thwarts, distinct from a difficulty overcome or a mere delay. -/
  prevented : List (Nat × Nat)

def blocked (s : Host) (x : Interrupted) :=
  suppliesLing s x.ordinary && (x.prevented.map Prod.snd).contains s.token

def Blocked (s : Host) (x : Interrupted) :=
  Ling s x.ordinary ∧ ∃ reason, (reason,s.token) ∈ x.prevented

theorem blocked_iff (s : Host) (x : Interrupted) : blocked s x = true ↔ Blocked s x := by
  simp [blocked,ling_iff,Blocked,List.mem_map]

def nonrealFuture (s : Host) (x : Interrupted) :=
  test (future x.time && blocked s x) [.grant "lṛṅ"]

def NonrealFuture (q : Query Interrupted) :=
  fixed q ∧ Future q.info.time ∧ Blocked q.source q.info ∧ q.proposed.op = .grant "lṛṅ"

private def causal : Ground :=
  ⟨156,[⟨root,.grant "liṅ"⟩,⟨root,.grant "lṛṭ"⟩]⟩
private def assured : Ground := ⟨152,[⟨root,.grant "liṅ"⟩]⟩
private def wondering : Ground := ⟨150,[⟨root,.grant "liṅ"⟩]⟩
private def residual : Ground := ⟨151,[⟨root,.grant "lṛṭ"⟩]⟩

-- coverage: 3.3.139 | exactNonrealFuture | Prevented future realization gives lṛṅ on any independent liṅ ground
-- reading: 3.3.139 | exactNonrealFuture | Kāśikā on a defect preventing realization with the broad inclusion of liṅ grounds | Time, occurrence-linked hindrance and independent ordinary prescription before conditional intervention | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactNonrealFuture : RuleExact "3.3.139" (check nonrealFuture) NonrealFuture := by
  refine ⟨?_, ⟨sample ⟨soon,causal,[(7,1)]⟩ (.grant "lṛṅ"), by decide⟩,
    ⟨sample ⟨soon,residual,[(7,1)]⟩ (.grant "lṛṅ"), by decide⟩⟩
  intro q
  simp [check_iff,nonrealFuture,test_iff,future_iff,blocked_iff,NonrealFuture,and_assoc]

def nonrealPast (s : Host) (x : Interrupted) :=
  test (past x.time && blocked s x && decide (151 < x.ordinary.number)) [.grant "lṛṅ"]

def NonrealPast (q : Query Interrupted) :=
  fixed q ∧ Past q.info.time ∧ Blocked q.source q.info ∧
    152 ≤ q.info.ordinary.number ∧ q.proposed.op = .grant "lṛṅ"

-- coverage: 3.3.140 | exactNonrealPast | The past also requires lṛṅ for prevented realization on liṅ grounds from utāpyos onward
-- reading: 3.3.140 | exactNonrealPast | Kāśikā construes the mandatory past provision from 3.3.152, with earlier options governed by the next rule | Time, thwarted event and numbered independent prescription and all its alternatives | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactNonrealPast : RuleExact "3.3.140" (check nonrealPast) NonrealPast := by
  refine ⟨?_, ⟨sample ⟨yesterday,assured,[(7,1)]⟩ (.grant "lṛṅ"), by decide⟩,
    ⟨sample ⟨yesterday,wondering,[(7,1)]⟩ (.grant "lṛṅ"), by decide⟩⟩
  intro q
  simp [check_iff,nonrealPast,test_iff,past_iff,blocked_iff,NonrealPast,and_assoc]
  intros
  omega

def earlyPast (s : Host) (x : Interrupted) :=
  test (past x.time && blocked s x &&
    decide (141 < x.ordinary.number ∧ x.ordinary.number ≤ 151)) [.grant "lṛṅ",.pass]

def EarlyPast (q : Query Interrupted) :=
  fixed q ∧ Past q.info.time ∧ Blocked q.source q.info ∧
    142 ≤ q.info.ordinary.number ∧ q.info.ordinary.number < 152 ∧
    (q.proposed.op = .grant "lṛṅ" ∨ q.proposed.op = .pass)

theorem interval (n : Nat) : (141 < n ∧ n ≤ 151) ↔ 142 ≤ n ∧ n < 152 := by omega

-- coverage: 3.3.141 | exactEarlyPast | In the intervening rules before utāpyos, prevented past liṅ grounds permit lṛṅ or the ordinary alternatives
-- reading: 3.3.141 | exactEarlyPast | Kāśikā takes ā as exclusive of 152. The interval only contributes where liṅ is supplied, first at 143 | Numbered ordinary prescription and its actual alternatives, prevented event and time | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactEarlyPast : RuleExact "3.3.141" (check earlyPast) EarlyPast := by
  refine ⟨?_, ⟨sample ⟨yesterday,wondering,[(7,1)]⟩ .pass, by decide⟩,
    ⟨sample ⟨yesterday,assured,[(7,1)]⟩ .pass, by decide⟩⟩
  intro q
  simp only [check_iff,earlyPast,test_iff,Bool.and_eq_true,past_iff,blocked_iff,decide_eq_true_eq,interval]
  simp [EarlyPast,and_assoc]

inductive Evaluation where
  | censure | disbelief | wonder | other
  deriving DecidableEq

structure Judgment where
  view : Evaluation
  attached : List Word

def disapprove (_ : Host) (j : Judgment) :=
  test (j.view == .censure && j.attached.any fun w =>
    w == .particle "api" || w == .particle "jātu") [.grant "laṭ"]

def Disapprove (q : Query Judgment) :=
  fixed q ∧ q.info.view = .censure ∧
    (.particle "api" ∈ q.info.attached ∨ .particle "jātu" ∈ q.info.attached) ∧
    q.proposed.op = .grant "laṭ"

-- coverage: 3.3.142 | exactDisapprove | Censure with api or jātu grants laṭ without a time condition or liṅ ground
-- reading: 3.3.142 | exactDisapprove | Kāśikā on garhā as censure displacing the separate time prescriptions and supplying no lṛṅ trigger | Semantic judgment and linked particle analyses | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactDisapprove : RuleExact "3.3.142" (check disapprove) Disapprove := by
  refine ⟨?_, ⟨sample ⟨.censure,[.particle "api"]⟩ (.grant "laṭ"), by decide⟩,
    ⟨sample ⟨.disbelief,[.particle "jātu"]⟩ (.grant "laṭ"), by decide⟩⟩
  intro q
  simp only [check_iff,disapprove,test_iff,Bool.and_eq_true,anyTwo]
  simp [Disapprove,and_assoc]

theorem pastBoundary :
    check earlyPast (sample ⟨yesterday,wondering,[(6,1)]⟩ (.grant "lṛṅ")) = true ∧
    check earlyPast (sample ⟨yesterday,residual,[(6,1)]⟩ (.grant "lṛṅ")) = false ∧
    check nonrealPast (sample ⟨yesterday,assured,[(6,2)]⟩ (.grant "lṛṅ")) = false ∧
    check nonrealFuture (sample ⟨soon,wondering,[(6,1)]⟩ .pass) = false := by decide

/-! ## Directives and qualifications of an agent

These questions enumerate alternatives at the stage before selecting
a particular construction to express a directive or qualification.
The actor can be understood as in "the mat is to be made by you",
or denoted directly by a suffix like tṛc or ṇini. No occurrence
of the adverb avaśyam is required by the semantic condition. -/

inductive Situation where
  | dispatch | permission | timely | instruction | other
  deriving DecidableEq

inductive Property where
  | apt | necessarilyActs | inDebt | able | other
  deriving DecidableEq

structure Request where
  mode : Situation
  time : Clock
  actor : Nat
  qualities : List (Nat × Property)
  normal : List License

def krtyas (s : Host) (x : Request) :=
  grants s x.normal [.krtyaAction,.krtyaObject,.krtyaExceptional]

def Krtya (q : Query Request) :=
  ∃ k z, License.mk q.source k z ∈ q.info.normal ∧
   (k = .krtyaAction ∨ k = .krtyaObject ∨ k = .krtyaExceptional) ∧
   q.proposed.op = .grant z

theorem krtyas_iff (q : Query Request) :
    q.proposed.op ∈ krtyas q.source q.info ↔ Krtya q := by
  rw [krtyas,grants_iff]
  simp only [List.mem_cons,List.not_mem_nil,or_false,Krtya]
  constructor
  · rintro ⟨k,hk,z,hz,e⟩
    exact ⟨k,z,hz,hk,e⟩
  · rintro ⟨k,z,hz,hk,e⟩
    exact ⟨k,hk,z,hz,e⟩

def directs (x : Request) :=
  [Situation.dispatch,.permission,.timely].contains x.mode

def Directs (x : Request) :=
  x.mode = .dispatch ∨ x.mode = .permission ∨ x.mode = .timely

theorem directs_iff (x : Request) : directs x = true ↔ Directs x := by
  simp [directs,Directs]

def imperative (s : Host) (x : Request) :=
  test (directs x) (.grant "loṭ" :: krtyas s x)

def Imperative (q : Query Request) :=
  fixed q ∧ Directs q.info ∧ (q.proposed.op = .grant "loṭ" ∨ Krtya q)

private def request : Request :=
  ⟨.dispatch,nextDay,9,[],[⟨root,.krtyaObject,"tavya"⟩,
     ⟨root,.krtyaObject,"anīyar"⟩,⟨root,.actionNominal,"ghañ"⟩]⟩

-- coverage: 3.3.163 | exactImperative | Dispatch, free permission or the opportune time admits loṭ and the ordinary kṛtya alternatives
-- reading: 3.3.163 | exactImperative | Kāśikā distinguishes dispatch from mere instruction and restores applicable kṛtyas alongside loṭ | Pragmatic situation and ordinary kṛtya analyses for the matter under consideration | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactImperative : RuleExact "3.3.163" (check imperative) Imperative := by
  refine ⟨?_, ⟨sample request (.grant "tavya"), by decide⟩,
    ⟨sample {request with mode := .instruction} (.grant "loṭ"), by decide⟩⟩
  intro q
  simp [check_iff,imperative,test_iff,directs_iff,krtyas_iff,Imperative]

def postponed (s : Host) (x : Request) :=
  test (delayed x.time && directs x) [.grant "liṅ"] ++
  test (delayed x.time) (imperative s x)

def Postponed (q : Query Request) :=
  fixed q ∧ Delayed q.info.time ∧ Directs q.info ∧
    (q.proposed.op = .grant "liṅ" ∨ q.proposed.op = .grant "loṭ" ∨ Krtya q)

-- coverage: 3.3.164 | exactPostponed | For these same three meanings beyond one muhūrta add liṅ to loṭ and the applicable kṛtyas
-- reading: 3.3.164 | exactPostponed | Kāśikā on ca preserving previously available alternatives, before the sma exception | Situation, times of the directed action, muhūrta scale and ordinary analyses | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactPostponed : RuleExact "3.3.164" (check postponed) Postponed := by
  refine ⟨?_, ⟨sample request (.grant "liṅ"), by decide⟩,
    ⟨sample {request with time := soon} (.grant "liṅ"), by decide⟩⟩
  intro q
  simp [check_iff,postponed,imperative,test_iff,directs_iff,krtyas_iff,delayed_iff,Postponed,and_assoc,←and_or_left]

/-- Qualities here are relative to this particular act. A debt for
repayment of a hundred is relevant to paying it, not to unrelated acts
of the same person. -/
def actorProperties (x : Request) :=
  (x.qualities.filter fun pair => pair.1 == x.actor).map Prod.snd

theorem actor_iff (x : Request) (p : Property) :
    p ∈ actorProperties x ↔ (x.actor,p) ∈ x.qualities := by
  simp [actorProperties,List.mem_map]

def qualified (s : Host) (x : Request) :=
  test ((actorProperties x).contains .apt)
    (.grant "liṅ" :: .grant "tṛc" :: krtyas s x)

def Qualified (q : Query Request) :=
  fixed q ∧ (q.info.actor,.apt) ∈ q.info.qualities ∧
    (q.proposed.op = .grant "liṅ" ∨ q.proposed.op = .grant "tṛc" ∨ Krtya q)

-- coverage: 3.3.169 | exactQualified | A fit agent licenses liṅ, agent tṛc and ordinary kṛtya constructions
-- reading: 3.3.169 | exactQualified | Kāśikā allows the agent of this action to be directly expressed or understood and carries liṅ by ca | Agent of the verbal event, attributed fitness and ordinary kṛtya analyses | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactQualified : RuleExact "3.3.169" (check qualified) Qualified := by
  refine ⟨?_, ⟨sample {request with qualities := [(9,.apt)]} (.grant "tṛc"), by decide⟩,
    ⟨sample {request with qualities := [(8,.apt)]} (.grant "liṅ"), by decide⟩⟩
  intro q
  simp [check_iff,qualified,test_iff,krtyas_iff,actor_iff,Qualified]

def committed (x : Request) :=
  [Property.necessarilyActs,.inDebt].any (actorProperties x).contains

def Committed (x : Request) :=
  (x.actor,.necessarilyActs) ∈ x.qualities ∨ (x.actor,.inDebt) ∈ x.qualities

theorem committed_iff (x : Request) : committed x = true ↔ Committed x := by
  simp [committed,actor_iff,Committed]

def debtor (_ : Host) (x : Request) :=
  test (committed x) [.grant "ṇini"]

def Debtor (q : Query Request) :=
  fixed q ∧ Committed q.info ∧ q.proposed.op = .grant "ṇini"

-- coverage: 3.3.170 | exactDebtor | Grant agent ṇini if the actor necessarily acts or owes the performance as a debt
-- reading: 3.3.170 | exactDebtor | Kāśikā treats necessity and indebtedness as qualifications of the denoted agent without requiring an upapada | Actor and the action-specific qualifications of each participant | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactDebtor : RuleExact "3.3.170" (check debtor) Debtor := by
  refine ⟨?_, ⟨sample {request with qualities := [(9,.inDebt)]} (.grant "ṇini"), by decide⟩,
    ⟨sample {request with qualities := [(8,.inDebt)]} (.grant "ṇini"), by decide⟩⟩
  intro q
  simp [check_iff,debtor,test_iff,committed_iff,Debtor]

def debtKrtya (s : Host) (x : Request) :=
  test (committed x) (krtyas s x)

def DebtKrtya (q : Query Request) :=
  fixed q ∧ Committed q.info ∧ Krtya q

-- coverage: 3.3.171 | exactDebtKrtya | Restore the kṛtya options in both domains of 170
-- reading: 3.3.171 | exactDebtKrtya | Kāśikā retains the two semantic qualifications and the independently applicable kṛtyas alongside the separate ṇini prescription | Actor, action-specific properties and previously licensed kṛtya analyses including special uses | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactDebtKrtya : RuleExact "3.3.171" (check debtKrtya) DebtKrtya := by
  refine ⟨?_, ⟨sample {request with qualities := [(9,.necessarilyActs)]} (.grant "anīyar"), by decide⟩,
    ⟨sample {request with qualities := [(9,.inDebt)]} (.grant "ghañ"), by decide⟩⟩
  intro q
  simp [check_iff,debtKrtya,test_iff,committed_iff,krtyas_iff,DebtKrtya]

def capable (s : Host) (x : Request) :=
  test ((actorProperties x).contains .able) (.grant "liṅ" :: krtyas s x)

def Capable (q : Query Request) :=
  fixed q ∧ (q.info.actor,.able) ∈ q.info.qualities ∧
    (q.proposed.op = .grant "liṅ" ∨ Krtya q)

-- coverage: 3.3.172 | exactCapable | An action presented as within the actor’s power licenses liṅ or the usual kṛtyas
-- reading: 3.3.172 | exactCapable | Kāśikā takes ability as qualifying the verbal meaning rather than requiring a separate occurrence of śak | Actor, capacity for this act and ordinary kṛtya analyses | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactCapable : RuleExact "3.3.172" (check capable) Capable := by
  refine ⟨?_, ⟨sample {request with qualities := [(9,.able)]} (.grant "liṅ"), by decide⟩,
    ⟨sample {request with qualities := [(9,.able)]} (.grant "tṛc"), by decide⟩⟩
  intro q
  simp [check_iff,capable,test_iff,actor_iff,krtyas_iff,Capable]

theorem directives :
    check postponed (sample request (.grant "loṭ")) = true ∧
    check postponed (sample request (.grant "tavya")) = true ∧
    check postponed (sample request (.grant "ghañ")) = false ∧
    check debtKrtya (sample {request with qualities := [(9,.inDebt)], normal := [⟨⟨"kṛ",7⟩,.krtyaObject,"tavya"⟩]} (.grant "tavya")) = false := by decide

/-! ## Connection of verbal meanings

The words in the first rule need not themselves be primary derivatives.
An Affixed record denotes an independently formed expression with an
analyzed verbal meaning. Thus the possession predicate underlying matup
is allowed. Its ordinary time is present. We take the general interpretation of the
governor, also defended on 3.4.1 in
[Padamañjarī](https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/चतुर्थः_पादः).
We record an actual transfer only when two temporal headings differ. An unaltered agreement already
has its ordinary license. -/

inductive Tense where
  | past | present | future
  deriving DecidableEq

structure Affixed where
  word : Host
  suffix : String
  time : Tense
  deriving DecidableEq

structure Pairing where
  dependent : Affixed
  main : Affixed
  /-- Directed dependencies from a qualifier to the meaning qualified. -/
  modifies : List (Nat × Nat)
  result : Affixed × Affixed

def adjust (p : Pairing) : Option (Affixed × Affixed) :=
  if p.dependent.word.token != p.main.word.token &&
    p.modifies.contains (p.dependent.word.token,p.main.word.token) &&
    p.main.time != p.dependent.time then
    some ({p.dependent with time := p.main.time},p.main)
  else none

def coordinatedTime (p : Pairing) := decide (adjust p = some p.result)

def CoordinatedTime (p : Pairing) :=
  p.dependent.word.token ≠ p.main.word.token ∧
  (p.dependent.word.token,p.main.word.token) ∈ p.modifies ∧
  p.main.time ≠ p.dependent.time ∧ p.result.2 = p.main ∧
  p.result.1.word = p.dependent.word ∧ p.result.1.suffix = p.dependent.suffix ∧
  p.result.1.time = p.main.time

private def owning : Affixed := ⟨⟨"go",8⟩,"matup",.present⟩
private def was : Affixed := ⟨⟨"as",4⟩,"laṅ",.past⟩
private def owned : Pairing :=
  ⟨owning,was,[(8,4)],({owning with time := .past},was)⟩

-- coverage: 3.4.1 | exactCoordinatedTime | A subordinate expression may retain its own affix while taking its governing predicate’s different time
-- reading: 3.4.1 | exactCoordinatedTime | Kāśikā and Nyāsa on direction of modification and taddhitas such as matup. This tests the permission when two times differ | Two ordinarily affixed expressions with verbal meanings, original temporal headings and directed dependencies | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.1.htm
theorem exactCoordinatedTime : RuleExact "3.4.1" coordinatedTime CoordinatedTime := by
  refine ⟨?_, ⟨owned, by decide⟩,
    ⟨{owned with modifies := [(4,8)]}, by decide⟩⟩
  intro q
  rcases q with ⟨d,m,r,⟨⟨w,a,t⟩,f⟩⟩
  simp [coordinatedTime,adjust,CoordinatedTime,and_assoc]
  intro _ _ _
  constructor
  · rintro ⟨hw,ha,hb,hf⟩
    exact ⟨hf.symm,hw.symm,ha.symm,hb.symm⟩
  · rintro ⟨hf,hw,ha,hb⟩
    exact ⟨hw.symm,ha.symm,hb.symm,hf.symm⟩

/-! ## The two special loṭ constructions

Each use of Act.lot records loṭ, the replacement with tiṅ status
in the selected pada, and the number of occurrences. For 3.4.2 this
includes repetition from the separate dvirvacana rule, required by
Kāśikā. The number of copies is independent of the grammatical
number of the agent. The output endings precede stem sandhi and
other changes, e.g. 6.4.105. In 3.4.3 a pass sends that predicate
to its ordinary inflection. The accompanying root is constrained
separately in 3.4.4–5. The operation follow records anuprayoga, not
word order. [Padamañjarī on 3.4.4](https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/चतुर्थः_पादः)
explicitly allows other positions.

The semantic group of 3.4.3 is a coordination of actions, in place
of the intensive sense of 3.4.2. The pinned automatic anuvṛtti list
also records kriyāsamabhihāra at 3.4.3. Kāśikā treats the two
situations separately, showing *different* coordinated actions
without the intensive duplication. -/

inductive Pada where
  | parasmai | atmane
  deriving DecidableEq

inductive Person where
  | speaker | listener | other
  deriving DecidableEq

inductive Number where
  | singular | dual | plural
  deriving DecidableEq

structure Agreement where
  pada : Pada
  person : Person
  number : Number

def endings (a : Agreement) (n : Nat) :=
  let plural := a.person == .listener && a.number == .plural
  match a.pada with
  | .parasmai => Act.lot "hi" n :: test plural [.lot "ta" n]
  | .atmane => Act.lot "sva" n :: test plural [.lot "dhvam" n]

def Lot (a : Agreement) (n : Nat) (op : Act) :=
  (a.pada = .parasmai ∧ op = .lot "hi" n ∨ a.pada = .atmane ∧ op = .lot "sva" n) ∨
  (a.person = .listener ∧ a.number = .plural ∧
    (a.pada = .parasmai ∧ op = .lot "ta" n ∨ a.pada = .atmane ∧ op = .lot "dhvam" n))

theorem endings_iff (a : Agreement) (n : Nat) (op : Act) :
    op ∈ endings a n ↔ Lot a n op := by
  cases h : a.pada <;> simp [endings,Lot,h,test_iff,and_assoc]

inductive Aspect where
  | repeated | intensive | simple
  deriving DecidableEq

structure Connected where
  verb : Agreement
  aspect : Aspect
  /-- Semantic dependence of each modifying act on its governing act. -/
  dependencies : List (Nat × Nat)
  /-- The coordinated acts whose aggregate is intended. Occurrences
  with different arguments have different identifiers even if their
  verbs are identical. Distinct from a mere list of lexical roots. -/
  conjuncts : List Nat

def connected (s : Host) (x : Connected) :=
  x.dependencies.any fun p => p.1 == s.token && p.2 != s.token

def ConnectedTo (s : Host) (x : Connected) :=
  ∃ t, (s.token,t) ∈ x.dependencies ∧ s.token ≠ t

theorem connected_iff (s : Host) (x : Connected) :
    connected s x = true ↔ ConnectedTo s x := by
  simp [connected,ConnectedTo,ne_comm]
  constructor
  · rintro ⟨_,b,h,rfl,ne⟩
    exact ⟨b,h,ne⟩
  · rintro ⟨t,h,ne⟩
    exact ⟨_,_,h,rfl,ne⟩

def repeated (s : Host) (x : Connected) :=
  test (connected s x && x.aspect != .simple) (endings x.verb 2)

def Repeated (q : Query Connected) :=
  fixed q ∧ ConnectedTo q.source q.info ∧
    (q.info.aspect = .repeated ∨ q.info.aspect = .intensive) ∧
    Lot q.info.verb 2 q.proposed.op

theorem repeated_iff (s : Host) (x : Connected) (op : Act) :
    op ∈ repeated s x ↔ ConnectedTo s x ∧
    (x.aspect = .repeated ∨ x.aspect = .intensive) ∧ Lot x.verb 2 op := by
  cases e : x.aspect <;> simp [repeated,test_iff,endings_iff,connected_iff,e]

private def iterative : Connected :=
  ⟨⟨.atmane,.listener,.plural⟩,.repeated,[(1,5)],[]⟩

private def series : Connected :=
  ⟨⟨.parasmai,.other,.singular⟩,.simple,[(1,5),(3,5),(4,5)],[1,3,4]⟩

-- coverage: 3.4.2 | exactRepeated | Linked repeated or intensive action requires loṭ and pada-specific hi or sva, retaining ta or dhvam as second plural options
-- reading: 3.4.2 | exactRepeated | Kāśikā on all times, tiṅ status and special replacements with the associated verbal repetition | Semantic dependence, iterative or intensive aspect, pada and underlying agreement | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.2.htm
theorem exactRepeated : RuleExact "3.4.2" (check repeated) Repeated := by
  refine ⟨?_, ⟨sample iterative (.lot "dhvam" 2), by decide⟩,
    ⟨sample {iterative with verb := ⟨.atmane,.listener,.dual⟩} (.lot "dhvam" 2), by decide⟩⟩
  intro q
  simp [check_iff,repeated_iff,Repeated]

def group (s : Host) (x : Connected) :=
  x.conjuncts.contains s.token && x.conjuncts.any (· != s.token) &&
  (x.dependencies.map Prod.snd).any fun t =>
    !x.conjuncts.contains t &&
    x.conjuncts.all fun e => x.dependencies.contains (e,t)

def Group (s : Host) (x : Connected) :=
  s.token ∈ x.conjuncts ∧ (∃ u ∈ x.conjuncts, u ≠ s.token) ∧
    ∃ t, t ∉ x.conjuncts ∧ ∀ e ∈ x.conjuncts, (e,t) ∈ x.dependencies

theorem group_iff (s : Host) (x : Connected) : group s x = true ↔ Group s x := by
  simp [group,Group,List.all_eq_true,and_assoc,List.mem_map]
  intro h _ _ _
  constructor
  · rintro ⟨_,t,_,ne,all⟩
    exact ⟨t,ne,all⟩
  · rintro ⟨t,ne,all⟩
    exact ⟨_,t,all _ h,ne,all⟩

def joined (s : Host) (x : Connected) :=
  test (group s x) (endings x.verb 1 ++ [.pass])

def Joined (q : Query Connected) :=
  fixed q ∧ Group q.source q.info ∧
    (Lot q.info.verb 1 q.proposed.op ∨ q.proposed.op = .pass)

-- coverage: 3.4.3 | exactJoined | Each coordinated predicate may take loṭ with the same pada and second plural options or ordinary inflection
-- reading: 3.4.3 | exactJoined | Kāśikā uses distinct coordinated acts, including distinct arguments of the same root, without requiring intensive repetition | Coordinated occurrence identifiers, their common governing act, pada and underlying agreement | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactJoined : RuleExact "3.4.3" (check joined) Joined := by
  refine ⟨?_, ⟨sample series .pass, by decide⟩,
    ⟨sample {series with conjuncts := [1,1]} (.lot "hi" 1), by decide⟩⟩
  intro q
  simp [check_iff,joined,test_iff,group_iff,endings_iff,Joined]

structure Follow where
  usage : Connected
  selected : Act

def resumeRoot (s : Host) (x : Follow) :=
  test ((repeated s x.usage).contains x.selected) [.follow s.base]

def ResumeRoot (q : Query Follow) :=
  fixed q ∧ ConnectedTo q.source q.info.usage ∧
    (q.info.usage.aspect = .repeated ∨ q.info.usage.aspect = .intensive) ∧
    Lot q.info.usage.verb 2 q.info.selected ∧ q.proposed.op = .follow q.source.base

-- coverage: 3.4.4 | exactResumeRoot | The intensive loṭ construction requires an accompanying use of the same root
-- reading: 3.4.4 | exactResumeRoot | Kāśikā on the first loṭ prescription requires identity even where a synonym would otherwise suffice | Actual analyzed predicate, its aspect and dependencies and selected loṭ outcome | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactResumeRoot : RuleExact "3.4.4" (check resumeRoot) ResumeRoot := by
  refine ⟨?_, ⟨sample ⟨iterative,.lot "sva" 2⟩ (.follow "kṛ"), by decide⟩,
    ⟨sample ⟨iterative,.lot "sva" 2⟩ (.follow "rac"), by decide⟩⟩
  intro q
  simp [check_iff,resumeRoot,test_iff,repeated_iff,ResumeRoot,and_assoc]

/-- The semantic classification lists the kinds of action instantiated
by each occurrence. A lexical sense pairs a root with the single
action-kind it expresses. A polysemous root cannot cover a group by
switching senses between conjuncts. -/
structure Collective extends Follow where
  classes : List (Nat × Nat)
  lexicon : List (String × Nat)

def shared (s : Host) (x : Collective) :=
  test ((joined s x.usage).contains x.selected && x.selected != .pass)
    ((x.lexicon.filter fun k =>
      x.usage.conjuncts.all fun e => x.classes.contains (e,k.2)).map
        (fun k => Act.follow k.1))

def Shared (q : Query Collective) :=
  fixed q ∧ Group q.source q.info.usage ∧
    Lot q.info.usage.verb 1 q.info.selected ∧
    ∃ name kind, (name,kind) ∈ q.info.lexicon ∧
      (∀ e ∈ q.info.usage.conjuncts, (e,kind) ∈ q.info.classes) ∧
      q.proposed.op = .follow name

theorem notPass (a : Agreement) (n : Nat) (op : Act) (h : Lot a n op) :
    op ≠ .pass := by
  rintro rfl
  simp [Lot] at h

theorem command_iff (s : Host) (x : Follow) :
    ((joined s x.usage).contains x.selected && x.selected != .pass) = true ↔
    Group s x.usage ∧ Lot x.usage.verb 1 x.selected := by
  simp [joined,test_iff,group_iff,endings_iff]
  constructor
  · rintro ⟨⟨g,h|e⟩,ne⟩
    · exact ⟨g,h⟩
    · contradiction
  · rintro ⟨g,h⟩
    exact ⟨⟨g,Or.inl h⟩,notPass _ _ _ h⟩

private def aggregate : Collective :=
  ⟨⟨series,.lot "hi" 1⟩,[(1,8),(3,8),(4,8),(1,7),(4,2),(3,2)],
    [("kṛ",8),("vidhā",7),("vidhā",2)]⟩

-- coverage: 3.4.5 | exactShared | Coordinated loṭ requires one accompanying verb expressing a common action of the entire group
-- reading: 3.4.5 | exactShared | Kāśikā and Nyāsa require a general term even when the same root occurs with different arguments | Coordinated construction with a selected form, lexical senses and semantic classes instantiated by each act | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactShared : RuleExact "3.4.5" (check shared) Shared := by
  refine ⟨?_, ⟨sample aggregate (.follow "kṛ"), by decide⟩,
    ⟨sample aggregate (.follow "vidhā"), by decide⟩⟩
  intro q
  simp only [check_iff,shared,test_iff,command_iff]
  simp [Shared,List.mem_map,List.all_eq_true,and_assoc]
  intro _ _ _
  constructor <;> rintro ⟨a,b,h,hb,e⟩ <;> exact ⟨a,b,h,hb,e.symm⟩

/-- In Kāśikā's food example bhuj, pā and khād share ingestion
(class 5). Drinking, class 6, does not include all three. This
tests the accompanying root against all the coordinated acts. -/
private def food : Collective :=
  ⟨⟨{series with verb := ⟨.atmane,.other,.singular⟩},.lot "sva" 1⟩,
   [(1,5),(3,5),(4,5),(3,6)],[("abhy-avahṛ",5),("pā",6)]⟩

theorem foodAndInflection :
    let bhuj : Host := ⟨"bhuj",1⟩
    check shared ⟨bhuj,food,⟨bhuj,.follow "abhy-avahṛ"⟩⟩ = true ∧
    check shared ⟨bhuj,food,⟨bhuj,.follow "pā"⟩⟩ = false ∧
    check shared ⟨bhuj,food,⟨root,.follow "abhy-avahṛ"⟩⟩ = false ∧
    check joined (sample {series with verb := ⟨.parasmai,.listener,.plural⟩}
      (.lot "ta" 1)) = true ∧
    check repeated (sample iterative (.lot "hi" 2)) = false ∧
    check repeated (sample iterative (.lot "sva" 1)) = false := by decide

/-! ## Vedic extensions

3.4.6 retains connection of verbal meanings at every time. Following
Kāśikā we carry only register and optionality to 7. The separate rule
8 makes leṭ mandatory in its two meanings, themselves causal liṅ
senses according to Nyāsa. Neither optional branch in 6–7 prejudges
which other forms ordinary rules would supply. -/

inductive Register where
  | common | vedic
  deriving DecidableEq

structure Verse where
  register : Register
  /-- Dependencies between verbal meanings. -/
  links : List (Nat × Nat)

def inVerse (s : Host) (v : Verse) :=
  test (v.register == .vedic && v.links.any fun e =>
    e.1 != e.2 && (e.1 == s.token || e.2 == s.token))
      [.grant "luṅ",.grant "laṅ",.grant "liṭ",.pass]

def InVerse (q : Query Verse) :=
  fixed q ∧ q.info.register = .vedic ∧
    (∃ t, q.source.token ≠ t ∧ ((q.source.token,t) ∈ q.info.links ∨
      (t,q.source.token) ∈ q.info.links)) ∧
    (q.proposed.op = .grant "luṅ" ∨ q.proposed.op = .grant "laṅ" ∨
      q.proposed.op = .grant "liṭ" ∨ q.proposed.op = .pass)

-- coverage: 3.4.6 | exactInVerse | Any temporal context permits Vedic luṅ, laṅ and liṭ alongside ordinary choices in connected verbal meanings
-- reading: 3.4.6 | exactInVerse | Kāśikā retains dhātusambandha and anyatarasyām, explicitly allowing the other regular lakāras | Register and semantic dependencies between predicate occurrences | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactInVerse : RuleExact "3.4.6" (check inVerse) InVerse := by
  refine ⟨?_, ⟨sample ⟨.vedic,[(3,1)]⟩ (.grant "liṭ"), by decide⟩,
    ⟨sample ⟨.vedic,[(3,5)]⟩ (.grant "liṭ"), by decide⟩⟩
  intro q
  simp [check_iff,inVerse,test_iff,InVerse,and_assoc]
  intro _ _ _
  constructor
  · rintro ⟨a,b,h,ne,rfl|rfl⟩
    · exact ⟨_,ne,Or.inl h⟩
    · exact ⟨_,Ne.symm ne,Or.inr h⟩
  · rintro ⟨t,ne,h|h⟩
    · exact ⟨_,_,h,ne,Or.inl rfl⟩
    · exact ⟨_,_,h,Ne.symm ne,Or.inr rfl⟩

structure VedicMood where
  register : Register
  ordinary : Ground

def subjunctive (s : Host) (v : VedicMood) :=
  test (v.register == .vedic && suppliesLing s v.ordinary)
    [.grant "leṭ",.pass]

def Subjunctive (q : Query VedicMood) :=
  fixed q ∧ q.info.register = .vedic ∧ Ling q.source q.info.ordinary ∧
    (q.proposed.op = .grant "leṭ" ∨ q.proposed.op = .pass)

-- coverage: 3.4.7 | exactSubjunctive | In Vedic liṅ meanings allow leṭ or ordinary inflection
-- reading: 3.4.7 | exactSubjunctive | Kāśikā takes the domain from prescriptions of liṅ such as causal dependence, retaining optionality before 8 | Register and ordinary analysis of the same predicate before Vedic and conditional intervention | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactSubjunctive : RuleExact "3.4.7" (check subjunctive) Subjunctive := by
  refine ⟨?_, ⟨sample ⟨.vedic,causal⟩ (.grant "leṭ"), by decide⟩,
    ⟨sample ⟨.vedic,residual⟩ (.grant "leṭ"), by decide⟩⟩
  intro q
  simp [check_iff,subjunctive,test_iff,ling_iff,Subjunctive,and_assoc]

inductive Connection where
  | exchange (performance returnAct : Nat)
  | conjecture (cause predicted : Nat)
  | statement (cause effect : Nat)
  deriving DecidableEq

structure Discourse where
  register : Register
  relations : List Connection

def specialMeaning (s : Host) (d : Discourse) :=
  d.relations.any fun
    | .exchange a b => a != b && (a == s.token || b == s.token)
    | .conjecture a b => a != b && b == s.token
    | .statement _ _ => false

def SpecialMeaning (s : Host) (d : Discourse) :=
  ∃ t, s.token ≠ t ∧ (.exchange s.token t ∈ d.relations ∨
    .exchange t s.token ∈ d.relations ∨ .conjecture t s.token ∈ d.relations)

theorem special_iff (s : Host) (d : Discourse) :
    specialMeaning s d = true ↔ SpecialMeaning s d := by
  simp only [specialMeaning,List.any_eq_true,SpecialMeaning]
  constructor
  · rintro ⟨l,h,g⟩
    cases l with
    | statement _ _ => contradiction
    | exchange a b =>
      simp at g
      rcases g with ⟨ne,rfl|rfl⟩
      · exact ⟨_,ne,Or.inl h⟩
      · exact ⟨_,Ne.symm ne,Or.inr (Or.inl h)⟩
    | conjecture a b =>
      simp at g
      rcases g with ⟨ne,rfl⟩
      exact ⟨_,Ne.symm ne,Or.inr (Or.inr h)⟩
  · rintro ⟨t,ne,h|h|h⟩
    · exact ⟨_,h,by simp [ne]⟩
    · exact ⟨_,h,by simp [Ne.symm ne]⟩
    · exact ⟨_,h,by simp [Ne.symm ne]⟩

def required (s : Host) (d : Discourse) :=
  test (d.register == .vedic && specialMeaning s d) [.grant "leṭ"]

def Required (q : Query Discourse) :=
  fixed q ∧ q.info.register = .vedic ∧ SpecialMeaning q.source q.info ∧
    q.proposed.op = .grant "leṭ"

-- coverage: 3.4.8 | exactRequired | Leṭ is required in a Vedic bargain or for an outcome conjectured from a cause
-- reading: 3.4.8 | exactRequired | Kāśikā with Nyāsa on mandatory leṭ in the two specialized causal liṅ senses, excluding mere assertion of causation | Register and directed dependencies of reciprocal performances or of predictions on grounds | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactRequired : RuleExact "3.4.8" (check required) Required := by
  refine ⟨?_, ⟨sample ⟨.vedic,[.conjecture 4 1]⟩ (.grant "leṭ"), by decide⟩,
    ⟨sample ⟨.vedic,[.exchange 4 1]⟩ .pass, by decide⟩⟩
  intro q
  simp [check_iff,required,test_iff,special_iff,Required,and_assoc]

/-- The common kṛtya meanings in 3.4.14 are fixed by 3.4.69–70.
The lexically special agent or instrument uses of individual
kṛtyas do not extend the rule, as Padamañjarī explains. An empty
object-role list denotes the intransitive use of this verb, not
merely silence about its object. The intended nominal expression
here is gerundival. The separate question of tavai in 3.4.9 and
its non-infinitival extension is left open. -/
inductive Denotation where
  | action
  | object (participant : Nat)
  | agent (participant : Nat)
  | instrument (participant : Nat)
  | other
  deriving DecidableEq

structure Gerundive where
  register : Register
  objects : List Nat
  meaning : Denotation

def vedicKrtya (_ : Host) (g : Gerundive) :=
  let roles := if g.objects.isEmpty then [Denotation.action] else
    g.objects.map Denotation.object
  test (g.register == .vedic && roles.contains g.meaning)
    (["tavai","ken","kenya","tvan"].map Act.grant)

def VedicKrtya (q : Query Gerundive) :=
  fixed q ∧ q.info.register = .vedic ∧
    ((q.info.objects = [] ∧ q.info.meaning = .action) ∨
      ∃ who ∈ q.info.objects, q.info.meaning = .object who) ∧
    (q.proposed.op = .grant "tavai" ∨ q.proposed.op = .grant "ken" ∨
      q.proposed.op = .grant "kenya" ∨ q.proposed.op = .grant "tvan")

-- coverage: 3.4.14 | exactVedicKrtya | Vedic tavai, ken, kenya or tvan in the common action and object meanings of kṛtyas
-- reading: 3.4.14 | exactVedicKrtya | Kāśikā with Padamañjarī restricts the common kṛtya senses by 3.4.70, excluding special lexical agent and instrument uses | Vedic register, the actual object analysis and the intended denotation of the gerundival expression | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/चतुर्थः_पादः
theorem exactVedicKrtya : RuleExact "3.4.14" (check vedicKrtya) VedicKrtya := by
  refine ⟨?_, ⟨sample ⟨.vedic,[6],.object 6⟩ (.grant "tvan"), by decide⟩,
    ⟨sample ⟨.vedic,[6],.action⟩ (.grant "kenya"), by decide⟩⟩
  intro q
  by_cases h : q.info.objects = []
  · simp [check_iff,vedicKrtya,test_iff,VedicKrtya,h,and_assoc]
  · simp [check_iff,vedicKrtya,test_iff,VedicKrtya,h,and_assoc,List.mem_map]
    intro _ _ _
    constructor <;> rintro ⟨who,hw,e⟩ <;> exact ⟨who,hw,e.symm⟩

theorem vedic_contrasts :
    check subjunctive (sample ⟨.vedic,causal⟩ .pass) = true ∧
    check required (sample ⟨.vedic,[.statement 4 1]⟩ (.grant "leṭ")) = false ∧
    check required (sample ⟨.vedic,[.exchange 1 3]⟩ (.grant "leṭ")) = true ∧
    check vedicKrtya (sample ⟨.common,[3],.object 3⟩ (.grant "tavai")) = false ∧
    check vedicKrtya (sample ⟨.vedic,[3],.agent 3⟩ (.grant "tavai")) = false := by decide

end Panini.Certified.FutureActions
