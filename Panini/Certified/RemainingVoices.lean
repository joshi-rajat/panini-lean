import Panini.RuleExact
import Panini.Table
import Panini.Batch.B016
import Panini.Batch.B017

/-!
# Pada selection and the grounds it can inherit

The test is at the level of the **series** of a proposed lakāra
substitute. It does not assert that a particular lakāra takes every
member of its series. An affirmative rule grants a series, a negative
one vetoes the specified ground for it. Failure of either test means
silence, not a licence for the opposite series. The Kāśikā
(https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/) distinguishes that residual step at 1.3.78.

Lexical fields identify the actual dhātupāṭha entry, including the
sense distinguishing homonyms. Each residual class includes all other
entries. A preverb list contains only upasargas for this action, nearest
first. A relational particle does not enter this list and a verbal
augment is transparent (Kāśikā 1.3.17). The object list includes even
implicit grammatical objects, identified by their referents.
-/
namespace Panini.Certified.RemainingVoices
open Batch
open B016 (Word)
open B017 (LaSubstitute Pada)

inductive Use where
  | agent | patient | process | karmaKartari
  deriving DecidableEq, Repr

inductive Force where
  | allow | cancel
  deriving DecidableEq, Repr

structure Test where
  member : LaSubstitute
  force : Force := .allow
  use : Use := .agent
  deriving Repr

private def m : Test := {member := .ting 9}
private def p : Test := {member := .ting 0}

def middle (q : Test) : Prop :=
  (∃ i, q.member = .ting i ∧ 9 ≤ i.val) ∨ q.member = .sanac ∨ q.member = .kanac

def active (q : Test) : Prop :=
  (∃ i, q.member = .ting i ∧ i.val < 9) ∨ q.member = .satr ∨ q.member = .kvasu

def acceptM (q : Test) : Prop := q.use = .agent ∧ q.force = .allow ∧ middle q
def acceptP (q : Test) : Prop := q.use = .agent ∧ q.force = .allow ∧ active q
def vetoM (q : Test) : Prop := q.use = .agent ∧ q.force = .cancel ∧ middle q
def vetoP (q : Test) : Prop := q.use = .agent ∧ q.force = .cancel ∧ active q

private def permits (q : Test) (f : Force) (ps : List Pada) : Bool :=
  q.use == .agent && q.force == f && ps.contains (B017.pada q.member)

private theorem p_iff (q : Test) :
    permits q .allow [.parasmai] = true ↔ acceptP q := by
  cases h : q.member <;> simp [permits, acceptP, active, h, B017.pada, and_assoc]

private theorem m_iff (q : Test) :
    permits q .allow [.atmane] = true ↔ acceptM q := by
  cases h : q.member <;> simp [permits, acceptM, middle, h, B017.pada, and_assoc]

private theorem noP_iff (q : Test) :
    permits q .cancel [.parasmai] = true ↔ vetoP q := by
  cases h : q.member <;> simp [permits, vetoP, active, h, B017.pada, and_assoc]

private theorem noM_iff (q : Test) :
    permits q .cancel [.atmane] = true ↔ vetoM q := by
  cases h : q.member <;> simp [permits, vetoM, middle, h, B017.pada, and_assoc]

private theorem both_iff (q : Test) :
    permits q .allow [.atmane,.parasmai] = true ↔ acceptM q ∨ acceptP q := by
  rw [← m_iff, ← p_iff]
  simp [permits, and_or_left]

inductive Root where
  | vad | jna | sru | smr | drs | sad | mr | kr | asBeing | bhu
  | budh | yudh | nas | jan | iNg | pru | dru | sruFlow
  | ad | paDrink | paProtect | dam | yam | yas | muh | ruc | nrt
  | vasDwell | vasClothe | dhet | other
  deriving DecidableEq, Repr

inductive Layer where
  | simple | san | causalNic | otherNic | other
  deriving DecidableEq, Repr

structure Verb where
  root : Root
  test : Test
  layer : Layer := .simple
  preverbs : List Word := []
  objects : List Nat := []
  deriving Repr

private theorem none_iff (xs : List Nat) :
    xs.isEmpty = true ↔ ∀ i, i ∉ xs := by
  cases xs with
  | nil => simp
  | cons x xs =>
    exact iff_of_false (by simp) (fun h => h x List.mem_cons_self)

private theorem first_iff (xs : List Word) (w : Word) :
    xs.head? = some w ↔ ∃ tail, xs = w :: tail := by
  cases xs <;> simp

/-! ## Joint utterance and disagreement

The participants and utterances are those of the action in question,
not every sound within earshot. The time key denotes simultaneity of
utterance in the intended analysis. A statement and its denial share
a content key with opposite polarities. -/

structure Speech where
  speaker : Nat
  human : Bool
  time : Nat
  claim : Nat
  positive : Bool
  deriving DecidableEq, Repr

structure Debate where
  verb : Verb
  first : Speech
  others : List Speech

def people (q : Debate) : Bool :=
  q.first.human && q.others.all Speech.human

def chorus (q : Debate) : Bool :=
  people q && q.others.all (fun x => x.time == q.first.time) &&
    q.others.any (fun x => x.speaker != q.first.speaker)

def voices (q : Debate) : List Speech := q.first :: q.others

def Human (q : Debate) : Prop := ∀ x ∈ voices q, x.human = true

def Joint (q : Debate) : Prop :=
  Human q ∧ (∀ x ∈ voices q, x.time = q.first.time) ∧
    ∃ x ∈ voices q, x.speaker ≠ q.first.speaker

private theorem human_iff (q : Debate) : people q = true ↔ Human q := by
  simp [people, Human, voices]

private theorem chorus_iff (q : Debate) : chorus q = true ↔ Joint q := by
  simp [chorus, Joint, human_iff, voices, List.all_eq_true, List.any_eq_true, and_assoc]

def plainVad (v : Verb) := v.layer == .simple && v.root == .vad

def speak (q : Debate) : Bool :=
  plainVad q.verb && chorus q && permits q.verb.test .allow [.atmane]

def speakSpec (q : Debate) : Prop :=
  q.verb.root = .vad ∧ q.verb.layer = .simple ∧ Joint q ∧ acceptM q.verb.test

private def speakers (t : Test) (time : Nat) : Debate :=
  ⟨{root := .vad, test := t}, ⟨7,true,0,1,true⟩, [⟨4,true,time,1,false⟩]⟩

-- coverage: 1.3.48 | exactChorus | Middle for vad in joint utterance by human speakers, before the specific option of 1.3.50.
-- reading: 1.3.48 | exactChorus | Kāśikā takes vyaktavāc as human and samuccāraṇa as speaking together | Root identity, participant and simultaneity analysis, construction and proposed l substitute | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactChorus : RuleExact "1.3.48" speak speakSpec := by
  constructor
  · intro q
    simp [speak, plainVad, chorus_iff, m_iff, speakSpec, and_assoc, and_left_comm, and_comm]
  · exact ⟨speakers m 0, by decide⟩
  · exact ⟨speakers m 1, by decide⟩

def echo (q : Debate) : Bool :=
  plainVad q.verb && people q && q.verb.preverbs.head? == some .anu &&
    q.verb.objects.isEmpty && permits q.verb.test .allow [.atmane]

def echoSpec (q : Debate) : Prop :=
  q.verb.root = .vad ∧ q.verb.layer = .simple ∧
    (∃ rest, q.verb.preverbs = .anu :: rest) ∧ Human q ∧
    (∀ i, i ∉ q.verb.objects) ∧ acceptM q.verb.test

-- coverage: 1.3.49 | exactEcho | Middle for intransitive anu-vad with human speakers, even a single speaker.
-- reading: 1.3.49 | exactEcho | Kāśikā continues vad and the human condition alone, as clarified by Bālamanoramā | Base identity, upasargas, speakers, full object roles, construction and proposed substitute | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactEcho : RuleExact "1.3.49" echo echoSpec := by
  constructor
  · intro q
    simp [echo, plainVad, m_iff, first_iff, ← none_iff, human_iff, echoSpec,
      and_assoc, and_left_comm, and_comm]
  · exact ⟨⟨{root := .vad, test := m, preverbs := [.anu]}, ⟨7,true,0,1,true⟩, []⟩, by decide⟩
  · exact ⟨⟨{root := .vad, test := m, preverbs := [.anu], objects := [2]},
      ⟨7,true,0,1,true⟩, []⟩, by decide⟩

def disagree (q : Debate) : Bool :=
  (voices q).any fun x => (voices q).any fun y =>
    x.speaker != y.speaker && x.claim == y.claim && x.positive != y.positive

def dispute (q : Debate) : Bool :=
  plainVad q.verb && chorus q && disagree q &&
    permits q.verb.test .allow [.atmane,.parasmai]

def disputeSpec (q : Debate) : Prop :=
  q.verb.root = .vad ∧ q.verb.layer = .simple ∧ Joint q ∧
    (∃ x ∈ voices q, ∃ y ∈ voices q, x.speaker ≠ y.speaker ∧
      x.claim = y.claim ∧ x.positive ≠ y.positive) ∧
    (acceptP q.verb.test ∨ acceptM q.verb.test)

-- coverage: 1.3.50 | exactDispute | Both series for vad when simultaneous human speakers contradict each other.
-- reading: 1.3.50 | exactDispute | Kāśikā reopens the 1.3.48 middle in vipralāpa and excludes speaking in succession | Joint event, speakers, claims and denials, root, construction and proposed substitute | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactDispute : RuleExact "1.3.50" dispute disputeSpec := by
  constructor
  · intro q
    simp [dispute, plainVad, disagree, List.any_eq_true, both_iff, disputeSpec,
      chorus_iff, and_assoc, and_left_comm, and_comm, or_comm]
  · exact ⟨speakers p 0, by decide⟩
  · exact ⟨speakers p 1, by decide⟩

/-! ## Direct desiderative grants and their two vetoes -/

def fourSan (v : Verb) : Bool :=
  v.layer == .san && [Root.jna, .sru, .smr, .drs].contains v.root

/- The grant of 57 is stated after its dependency on 62 below. -/

/-- Only the grant of 57 is at issue. In the intransitive case 45
already supplies a ground for inheritance under 62. See Nyāsa at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.58.htm . -/
def vetoJna (v : Verb) : Bool :=
  fourSan v && v.root == .jna && v.preverbs.head? == some .anu &&
    !v.objects.isEmpty && permits v.test .cancel [.atmane]

def anuSpec (v : Verb) : Prop :=
  v.layer = .san ∧ v.root = .jna ∧ (∃ tail, v.preverbs = .anu :: tail) ∧
    (∃ x, x ∈ v.objects) ∧ vetoM v.test

-- coverage: 1.3.58 | exactAnu | Cancel the 1.3.57 middle in transitive anu-jñā with san.
-- reading: 1.3.58 | exactAnu | Kāśikā and Nyāsa limit the effective veto to transitive uses, preserving 1.3.45 via 1.3.62 | Root, layer, nearest upasarga, object roles, construction and proposed veto | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactAnu : RuleExact "1.3.58" vetoJna anuSpec := by
  constructor
  · intro v
    by_cases h : v.root = .jna <;>
      simp [vetoJna, fourSan, anuSpec, noM_iff, first_iff, h, and_assoc]
    cases v.objects <;> simp
  · exact ⟨{root := .jna, layer := .san, test := {m with force := .cancel},
            objects := [3], preverbs := [.anu]}, by decide⟩
  · exact ⟨{root := .jna, layer := .san, test := {m with force := .cancel},
            preverbs := [.anu]}, by decide⟩

def vetoSru (v : Verb) : Bool :=
  fourSan v && v.root == .sru &&
    [some Word.prati, some .aang].contains v.preverbs.head? &&
    permits v.test .cancel [.atmane]

def hearingSpec (v : Verb) : Prop :=
  v.layer = .san ∧ v.root = .sru ∧
    ((∃ tail, v.preverbs = .prati :: tail) ∨ (∃ tail, v.preverbs = .aang :: tail)) ∧
    vetoM v.test

-- coverage: 1.3.59 | exactHearing | Cancel the direct middle for the desiderative of śru prefixed by prati or āṅ.
-- reading: 1.3.59 | exactHearing | Kāśikā requires a true upasarga, so a relational prati outside the verbal chain is irrelevant | Base, san derivation, ordered verbal modifiers, construction and proposed veto | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactHearing : RuleExact "1.3.59" vetoSru hearingSpec := by
  constructor
  · intro v
    by_cases h : v.root = .sru <;>
      simp [vetoSru, fourSan, hearingSpec, noM_iff, first_iff, h, and_assoc]
  · exact ⟨{root := .sru, layer := .san, test := {m with force := .cancel},
            preverbs := [.prati]}, by decide⟩
  · exact ⟨{root := .sru, layer := .san, test := {m with force := .cancel},
            objects := [2]}, by decide⟩

/-! ## The intended environment at the base

A planned suffix records its it markers even before insertion. In
particular śit relates the root to the anticipated vikaraṇa. A later
śit beyond another intervening layer cannot serve as this cause. See
Nyāsa https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.60.htm .
-/
inductive Lakara where
  | lung | ling | other
  deriving DecidableEq, Repr

structure Plan where
  verb : Verb
  lakara : Lakara
  suffixes : List (List Sound)
  deriving Repr

def anticipates (q : Plan) : Bool :=
  q.suffixes.head?.any (fun markers => markers.contains .«ś»)

def Shit (q : Plan) : Prop :=
  ∃ marks rest, q.suffixes = marks :: rest ∧ Sound.«ś» ∈ marks

private theorem anticipates_iff (q : Plan) : anticipates q = true ↔ Shit q := by
  cases h : q.suffixes <;> simp [anticipates, Shit, h]

def sad (q : Plan) : Bool :=
  q.verb.layer == .simple && q.verb.root == .sad && anticipates q &&
    permits q.verb.test .allow [.atmane]

def sadSpec (q : Plan) : Prop :=
  q.verb.layer = .simple ∧ q.verb.root = .sad ∧ Shit q ∧ acceptM q.verb.test

-- coverage: 1.3.60 | exactSad | Middle for śad of falling apart where the root is the base of a prospective śit.
-- reading: 1.3.60 | exactSad | Kāśikā and Nyāsa take śit prospectively, avoiding any need for prior actual insertion | Lexical entry, derivational layer, intended suffix sequence with markers, construction and candidate | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactSad : RuleExact "1.3.60" sad sadSpec := by
  constructor
  · intro q
    simp [sad, sadSpec, anticipates_iff, m_iff, and_assoc]
  · exact ⟨⟨{root := .sad, test := m}, .other, [[.«ś»]]⟩, by decide⟩
  · exact ⟨⟨{root := .sad, test := m}, .other, [[],[.«ś»]]⟩, by decide⟩

/-- This one is a restriction on the ṅit middle, not only a grant.
The veto outside the named environments is the negative half of it. -/
def dying (q : Plan) : Bool :=
  let f := if anticipates q || [Lakara.lung,.ling].contains q.lakara
    then Force.allow else Force.cancel
  q.verb.layer == .simple && q.verb.root == .mr &&
    permits q.verb.test f [.atmane]

def deathGround (q : Plan) : Prop :=
  Shit q ∨ q.lakara = .lung ∨ q.lakara = .ling

def dyingSpec (q : Plan) : Prop :=
  q.verb.layer = .simple ∧ q.verb.root = .mr ∧
  ((deathGround q ∧ acceptM q.verb.test) ∨ (¬deathGround q ∧ vetoM q.verb.test))

-- coverage: 1.3.61 | exactMr | Restrict mṛṅ's lexical middle to luṅ, liṅ or the inherited śit environment and cancel it elsewhere.
-- reading: 1.3.61 | exactMr | Kāśikā explicitly reads niyama, including the negative result in ordinary futures | Entry, derivational stage, prospective suffix markers, underlying lakāra, construction and proposed decision | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactMr : RuleExact "1.3.61" dying dyingSpec := by
  constructor
  · intro q
    by_cases g : Shit q ∨ q.lakara = .lung ∨ q.lakara = .ling <;>
      simp [dying, dyingSpec, deathGround, anticipates_iff, g, m_iff, noM_iff, and_assoc]
  · exact ⟨⟨{root := .mr, test := m}, .ling, []⟩, by decide⟩
  · exact ⟨⟨{root := .mr, test := m}, .other, [[]]⟩, by decide⟩

/-! ## Inheritance, restriction and the residual rule

These three rules are operations on *other* prescriptions. The input
is their local analysis for one complete reading of an action, including
a choice of branch wherever an upstream option was exercised. It is a
ledger, not a precomputed pada. Each ground points to a particular stem
occurrence, identifies its prescription, and records the conjunction of
facts furnishing the ground. Alternative sufficient grounds have
separate records. A prohibition or a declined option withdraws just its
own ground, by occurrence and record number.

The reconstruction here decides which grounds actually survive. It
looks for every required fact, suppresses withdrawn grounds and tests the
series. In particular a second grant for the same stem can still hold.
Lexical and semantic properties of a stem and its prefix chain are
distinguished from conditions on what follows that stem. When san
intervenes the latter conditions must be reconsidered at the seam,
even if the outer verb eventually has śit or liṅ. -/

inductive Seam where
  | beforeSan | beforeAm | other
  deriving DecidableEq, Repr

inductive Evidence where
  | lexical (id : Nat)
  | semantic (id : Nat)
  | upasarga (w : Word)
  | itMarker (x : Sound)
  | immediate (a : Seam)
  | nextMarker (x : Sound)
  | nextLakara (l : Lakara)
  | nextProperty (id : Nat)
  deriving DecidableEq, Repr

structure Ground where
  occurrence : Nat
  serial : Nat
  series : Pada
  needs : List Evidence
  deriving DecidableEq, Repr

structure Record where
  occurrence : Nat
  facts : List Evidence
  grounds : List Ground
  withdrawn : List (Nat × Nat) := []
  deriving Repr

/-- Only properties of the immediate right context change. -/
private def stable : Evidence → Bool
  | .lexical _ | .semantic _ | .upasarga _ | .itMarker _ => true
  | _ => false

def underSan (es : List Evidence) :=
  Evidence.immediate .beforeSan :: es.filter stable

def groundsFor (r : Record) (facts : List Evidence) : List Ground :=
  r.grounds.filter fun g =>
    g.occurrence == r.occurrence && g.series == .atmane &&
    !r.withdrawn.contains (g.occurrence,g.serial) &&
    g.needs.all (fun x => facts.contains x)

def valid (r : Record) (g : Ground) : Prop :=
  g ∈ r.grounds ∧ g.occurrence = r.occurrence ∧ g.series = .atmane ∧
    (r.occurrence,g.serial) ∉ r.withdrawn

def supported (g : Ground) (facts : List Evidence) : Prop :=
  ∀ x ∈ g.needs, x ∈ facts

private theorem ground_iff (r : Record) (fs : List Evidence) (g : Ground) :
    g ∈ groundsFor r fs ↔ valid r g ∧ supported g fs := by
  by_cases h : g.occurrence = r.occurrence <;>
    simp [groundsFor, valid, supported, h, and_assoc]

def live (r : Record) := groundsFor r r.facts

def hasMiddle (r : Record) : Prop :=
  ∃ g, valid r g ∧ supported g r.facts

private theorem live_iff (r : Record) : live r ≠ [] ↔ hasMiddle r := by
  simp only [hasMiddle, ← ground_iff, live]
  cases groundsFor r r.facts <;> simp

private theorem empty_iff (r : Record) : (live r).isEmpty = true ↔ ¬hasMiddle r := by
  simp [← live_iff]

structure Inheritance where
  source : Record
  extension : Layer
  test : Test

def copySan (q : Inheritance) : Bool :=
  let retained := groundsFor q.source (underSan q.source.facts)
  q.extension == .san &&
    (live q.source).any (fun g => retained.contains g) &&
    permits q.test .allow [.atmane]

def survives (x : Evidence) : Prop :=
  match x with
  | .immediate a => a = .beforeSan
  | .nextMarker _ | .nextLakara _ | .nextProperty _ => False
  | _ => True

def copySpec (q : Inheritance) : Prop :=
  q.extension = .san ∧
    (∃ g, valid q.source g ∧ supported g q.source.facts ∧ ∀ x ∈ g.needs, survives x) ∧
    acceptM q.test

private theorem stays (g : Ground) (fs : List Evidence) (h : supported g fs) :
    supported g (underSan fs) ↔ ∀ x ∈ g.needs, survives x := by
  have k (x : Evidence) (hx : x ∈ g.needs) : x ∈ underSan fs ↔ survives x := by
    have he := h x hx
    cases x <;> simp_all [underSan, stable, survives]
  exact forall_congr' fun x => forall_congr' fun hx => k x hx

private def exampleRecord (es : List Evidence) : Record :=
  {occurrence := 7, facts := es, grounds := [⟨7,12,.atmane,es⟩]}

-- coverage: 1.3.62 | exactInherit | A san extension inherits the prior middle exactly through a surviving, unwithdrawn ground with the same cause.
-- reading: 1.3.62 | exactInherit | Kāśikā with Nyāsa excludes lost right-context conditions and already defeated grants, independently of direct grants to san | Complete earlier ground records and withdrawals for the chosen reading, immediate versus stable evidence, extension and proposed series | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactInherit : RuleExact "1.3.62" copySan copySpec := by
  constructor
  · intro q
    simp only [copySan, copySpec, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, live,
      ground_iff, List.contains_iff_mem, m_iff, and_assoc]
    apply and_congr_right
    intro _
    apply and_congr_left
    intro _
    apply exists_congr
    intro g
    by_cases hv : valid q.source g
    · by_cases hs : supported g q.source.facts
      · simp [hv,hs,stays g _ hs]
      · simp [hv,hs]
    · simp [hv]
  · exact ⟨⟨exampleRecord [.upasarga .ni, .lexical 17], .san, m⟩, by decide⟩
  · exact ⟨⟨exampleRecord [.itMarker .«ṅ», .nextLakara .lung], .san, m⟩, by decide⟩

theorem withdrawnCannotTransmit :
    copySan ⟨{exampleRecord [.upasarga .anu, .semantic 32] with withdrawn := [(7,12)]},
      .san, m⟩ = false := by decide

/-! ## What 57 adds to the inheritance rule

The Kāśikā gives this prescription only the remaining cases after
1.3.62. The record for the stem immediately preceding san is supplied
as for 62. For example, it includes the analyses of 1.3.44–46 for
jñā and the relevant sam conditions discussed under 57. In addition
we check transitivity of jñā directly. Nyāsa on 1.3.58 explicitly
reserves intransitive jñā for 45 via 62, including after anu. -/
structure DirectSan where
  verb : Verb
  source : Record

def asInheritance (q : DirectSan) : Inheritance :=
  ⟨q.source,q.verb.layer,q.verb.test⟩

def desiderative (q : DirectSan) : Bool :=
  fourSan q.verb && !(q.verb.root == .jna && q.verb.objects.isEmpty) &&
    permits q.verb.test .allow [.atmane] && !copySan (asInheritance q)

def sanSpec (q : DirectSan) : Prop :=
  q.verb.layer = .san ∧
    (q.verb.root = .jna ∨ q.verb.root = .sru ∨
     q.verb.root = .smr ∨ q.verb.root = .drs) ∧
    (q.verb.root = .jna → q.verb.objects ≠ []) ∧ acceptM q.verb.test ∧
    ¬∃ g, valid q.source g ∧ supported g q.source.facts ∧ ∀ x ∈ g.needs, survives x

-- coverage: 1.3.57 | exactFourSan | The extra direct grant for san on jñā, śru, smṛ or dṛś excludes inherited cases and requires transitivity for jñā.
-- reading: 1.3.57 | exactFourSan | Kāśikā on the residue after 1.3.62 with Nyāsa on 1.3.58, before the two direct vetoes | Base and san layer, full object roles, earlier ground records and withdrawals for that base, construction and proposed substitute | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactFourSan : RuleExact "1.3.57" desiderative sanSpec := by
  constructor
  · intro q
    have hi : copySan (asInheritance q) = false ↔ ¬copySpec (asInheritance q) := by
      rw [← exactInherit.iff_spec]
      cases copySan (asInheritance q) <;> decide
    by_cases h : q.verb.root = .jna <;>
      simp [desiderative, fourSan, m_iff, sanSpec, h, and_assoc]
    all_goals
      intro hs _ hm
      rw [hi]
      simp [copySpec, asInheritance, hs, hm]
  · exact ⟨⟨{root := .smr, layer := .san, test := m}, ⟨7,[],[],[]⟩⟩, by decide⟩
  · exact ⟨⟨{root := .jna, layer := .san, test := m, preverbs := [.anu]},
        exampleRecord [.semantic 45]⟩, by decide⟩

theorem intransitiveAnu :
    let q : DirectSan :=
      ⟨{root := .jna, layer := .san, test := m, preverbs := [.anu]},
        exampleRecord [.semantic 45]⟩
    copySan (asInheritance q) = true ∧ desiderative q = false ∧
      vetoJna {q.verb with test := {m with force := .cancel}} = false := by decide

/-- The target verb is the following predicate. `auxiliary` records
its grammatical use, not just linear adjacency. Its series is controlled
by the ām host, not the auxiliary's own agent-benefit features. -/
structure Auxiliary where
  host : Record
  finalAffix : Seam
  auxiliary : Bool
  verb : Verb

def auxiliaryRun (q : Auxiliary) : Bool :=
  let f := if (live q.host).isEmpty then Force.cancel else Force.allow
  q.finalAffix == .beforeAm && q.auxiliary &&
    q.verb.layer == .simple && q.verb.root == .kr && permits q.verb.test f [.atmane]

def auxiliarySpec (q : Auxiliary) : Prop :=
  q.finalAffix = .beforeAm ∧ q.auxiliary ∧ q.verb.layer = .simple ∧ q.verb.root = .kr ∧
    ((hasMiddle q.host ∧ acceptM q.verb.test) ∨
     (¬hasMiddle q.host ∧ vetoM q.verb.test))

-- coverage: 1.3.63 | exactAuxiliary | The middle of auxiliary kṛñ after ām is supplied and restricted by the middle grounds of its host.
-- reading: 1.3.63 | exactAuxiliary | Kāśikā gives both vidhi and niyama, excluding as and bhū despite their independent availability as auxiliaries | Host's analyzed grounds, final ām, auxiliary role, root, construction and proposed decision | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactAuxiliary : RuleExact "1.3.63" auxiliaryRun auxiliarySpec := by
  constructor
  · intro q
    cases h : (live q.host).isEmpty <;>
      simp [auxiliaryRun, auxiliarySpec, ← live_iff, m_iff, noM_iff, and_assoc,
        show (live q.host = []) = ((live q.host).isEmpty = true) from by simp, h]
  · exact ⟨⟨exampleRecord [.lexical 1], .beforeAm, true, {root := .kr, test := m}⟩, by decide⟩
  · exact ⟨⟨exampleRecord [.lexical 1], .beforeAm, true, {root := .bhu, test := m}⟩, by decide⟩

structure Residual where
  analysis : Record
  test : Test

def defaultRun (q : Residual) : Bool :=
  (live q.analysis).isEmpty && permits q.test .allow [.parasmai]

def defaultSpec (q : Residual) : Prop :=
  (∀ g, valid q.analysis g → ∃ x ∈ g.needs, x ∉ q.analysis.facts) ∧ acceptP q.test

-- coverage: 1.3.78 | exactResidual | Parasmaipada by default only for a true agent when no earlier middle ground remains effective.
-- reading: 1.3.78 | exactResidual | Kāśikā tests the residue by root and qualification, excluding karmakartṛ by the repeated agent requirement, before later overrides | Complete prior grounds of the selected reading, their evidence and withdrawals, construction and proposed member | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactResidual : RuleExact "1.3.78" defaultRun defaultSpec := by
  constructor
  · intro q
    simp only [defaultRun, Bool.and_eq_true, empty_iff, p_iff, defaultSpec]
    simp [hasMiddle, supported]
  · exact ⟨⟨{exampleRecord [.upasarga .ni] with facts := [.upasarga .pra]},p⟩, by decide⟩
  · exact ⟨⟨exampleRecord [.upasarga .ni],p⟩, by decide⟩

/-! ## Causation

The verb's outer layer identifies the actual attachment, and the input
layer is the immediately preceding predicate, possibly itself derived.
For lexical rules the root key denotes the input entry as a whole.
`inputObjects` is the list of grammatical objects before causativization
and `inputAgent` the corresponding agent (the causee). A coordinated
referent can itself have a single key.

In 1.3.67 the original object is also the target of the *same* action
under causation and is now the grammatical agent. The target is
separate from the new object role a causee can acquire. As in the
Kāśikā's elephant example, an agent that is also the target is included
here. The reinforced exclusion of karmakartṛ in 1.3.78 comes later.
-/
inductive Sense where
  | adhyana | ingestion | vibration | other
  deriving DecidableEq, Repr

structure Causal where
  verb : Verb
  inputLayer : Layer := .simple
  inputObjects : List Nat := []
  inputAgent : Nat := 0
  sentient : List Nat := []
  sense : Sense := .other

structure Promotion extends Causal where
  originalAction : Nat
  causedAction : Nat
  retainedTarget : Nat
  newAgent : Nat

def promotes (q : Promotion) : Bool :=
  q.verb.layer == .causalNic &&
    ![Layer.causalNic, .otherNic].contains q.inputLayer &&
    q.originalAction == q.causedAction && q.sense != .adhyana &&
    q.inputObjects.any (fun o => o == q.retainedTarget && o == q.newAgent) &&
    [Use.agent, .karmaKartari].contains q.verb.test.use &&
    permits {q.verb.test with use := .agent} .allow [.atmane]

def promotionSpec (q : Promotion) : Prop :=
  q.verb.layer = .causalNic ∧ q.inputLayer ≠ .causalNic ∧ q.inputLayer ≠ .otherNic ∧
    q.originalAction = q.causedAction ∧ q.sense ≠ .adhyana ∧
    q.retainedTarget ∈ q.inputObjects ∧ q.retainedTarget = q.newAgent ∧
    (q.verb.test.use = .agent ∨ q.verb.test.use = .karmaKartari) ∧
    q.verb.test.force = .allow ∧ middle q.verb.test

private def promotion (x : Nat) : Promotion :=
  {verb := {root := .other, test := m, layer := .causalNic}, inputObjects := [2],
   originalAction := 3, causedAction := 3, retainedTarget := x, newAgent := 2}

-- coverage: 1.3.67 | exactPromotion | Middle for causal ṇic when the same non-ṇi object's role is preserved and it becomes the agent of the same action, except in ādhyāna.
-- reading: 1.3.67 | exactPromotion | Kāśikā's samānakriyā and ananyakarman tests, excluding ādhyāna and even a noncausative ṇic in the input | Both layers, action identities, object roles, intended target and agent, sense and candidate | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactPromotion : RuleExact "1.3.67" promotes promotionSpec := by
  constructor
  · intro q
    by_cases h : q.newAgent = q.retainedTarget
    · simp [promotes, List.any_eq_true, m_iff, acceptM, middle, promotionSpec,
        not_or, h, and_assoc]
    · simp [promotes, List.any_eq_true, m_iff, acceptM, middle, promotionSpec,
        not_or, h, Ne.symm h, and_assoc]
  · exact ⟨promotion 2, by decide⟩
  · exact ⟨promotion 5, by decide⟩

/-! The following three are direct active grounds even when 1.3.74
would otherwise grant the middle. For the lexical rule budh is
'avagamane', yudh 'samprahāre', naś 'adarśane', jan 'prādurbhāve',
iṅ 'adhyayane'. Pru, dru and sru are the motion entries, including
their non-motion uses here. The last is sru, not śru 'hear'.
See Nyāsa https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.86.htm .
-/

def listed (q : Causal) : Bool :=
  q.verb.layer == .causalNic && q.inputLayer == .simple &&
    [Root.budh, .yudh, .nas, .jan, .iNg, .pru, .dru, .sruFlow].contains q.verb.root &&
    permits q.verb.test .allow [.parasmai]

def listedSpec (q : Causal) : Prop :=
  q.verb.layer = .causalNic ∧ q.inputLayer = .simple ∧
    (q.verb.root = .budh ∨ q.verb.root = .yudh ∨ q.verb.root = .nas ∨
     q.verb.root = .jan ∨ q.verb.root = .iNg ∨ q.verb.root = .pru ∨
     q.verb.root = .dru ∨ q.verb.root = .sruFlow) ∧ acceptP q.verb.test

private def causing (r : Root) (t : Test) : Causal :=
  {verb := {root := r, layer := .causalNic, test := t}}

-- coverage: 1.3.86 | exactEight | Active for causatives of the eight named roots, even without a conscious input agent or a motion sense.
-- reading: 1.3.86 | exactEight | Kāśikā's independent lexical exception to 1.3.74, with the entries distinguished by Nyāsa | Input lexical entry, both layers, construction and candidate substitute | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactEight : RuleExact "1.3.86" listed listedSpec := by
  constructor
  · intro q
    simp [listed, listedSpec, p_iff, and_assoc]
  · exact ⟨causing .sruFlow p, by decide⟩
  · exact ⟨causing .sru p, by decide⟩

/-- The separate ad exception in Kāśikā 87 applies to the lexical
entry 'eat'. Calana is glossed as shaking, not travel in general. -/
private def semanticGround (q : Causal) : Bool :=
  q.verb.layer == .causalNic &&
    [Sense.ingestion, .vibration].contains q.sense &&
    !(q.inputLayer == .simple && q.verb.root == .ad)

def semantic (q : Causal) : Bool :=
  semanticGround q && permits q.verb.test .allow [.parasmai]

def SemanticCause (q : Causal) : Prop :=
  q.verb.layer = .causalNic ∧ (q.sense = .ingestion ∨ q.sense = .vibration) ∧
    ¬(q.inputLayer = .simple ∧ q.verb.root = .ad)

def semanticSpec (q : Causal) : Prop := SemanticCause q ∧ acceptP q.verb.test

private theorem semantic_iff (q : Causal) : semanticGround q = true ↔ SemanticCause q := by
  by_cases h : q.inputLayer = .simple <;> simp [semanticGround, SemanticCause, h, and_assoc]

-- coverage: 1.3.87 | exactSemantic | Active from causal ṇic after a root meaning ingestion or shaking, with the ad exclusion.
-- reading: 1.3.87 | exactSemantic | Kāśikā including the ad prohibition, with calana as kampana, before the further restrictions of 1.3.89 | Input lexical identity and sense, derivational layers, construction and proposed substitute | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactSemantic : RuleExact "1.3.87" semantic semanticSpec := by
  constructor
  · intro q
    simp [semantic, semantic_iff, p_iff, semanticSpec]
  · exact ⟨{causing .other p with sense := .vibration}, by decide⟩
  · exact ⟨{causing .ad p with sense := .ingestion}, by decide⟩

/-- In contrast with 67, aṇau here excludes a preceding *causative*
ṇic only. A curādi formation does not fail simply for having its
noncausative ṇic. See also Nyāsa at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.88.htm . -/
private def roleGround (q : Causal) : Bool :=
  q.verb.layer == .causalNic && q.inputLayer != .causalNic &&
    q.inputObjects.isEmpty && q.sentient.contains q.inputAgent

def byRole (q : Causal) : Bool :=
  roleGround q && permits q.verb.test .allow [.parasmai]

def RoleCause (q : Causal) : Prop :=
  q.verb.layer = .causalNic ∧ q.inputLayer ≠ .causalNic ∧
    (∀ i, i ∉ q.inputObjects) ∧ q.inputAgent ∈ q.sentient

def roleSpec (q : Causal) : Prop := RoleCause q ∧ acceptP q.verb.test

private theorem role_iff (q : Causal) : roleGround q = true ↔ RoleCause q := by
  simp [roleGround, RoleCause, ← none_iff, and_assoc]

-- coverage: 1.3.88 | exactRole | Active for a causative whose noncausative input is intransitive with a conscious agent.
-- reading: 1.3.88 | exactRole | Kāśikā excludes an earlier causative ṇic but expressly keeps noncausative ṇic, before 1.3.89 | Both derivational layers, input object roles and agent, referent sentience, construction and candidate | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactRole : RuleExact "1.3.88" byRole roleSpec := by
  constructor
  · intro q
    simp [byRole, role_iff, p_iff, roleSpec]
  · exact ⟨{causing .other p with inputLayer := .otherNic, sentient := [0]}, by decide⟩
  · exact ⟨{causing .other p with inputLayer := .causalNic, sentient := [0]}, by decide⟩

/-- The lexical keys here are pā 'drink', dam 'become calm',
yam of cessation and yas of exertion after āṅ, muh after pari,
ruc 'shine', nṛt 'dance', vad 'speak', vas 'dwell', and the
supplementary dheṭ 'drink'. The protecting pā and clothing vas are
excluded homonyms. See Nyāsa at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.89.htm .
The veto targets 87 or 88. It neither cancels the unrelated residual
grant nor confers a middle without the conditions of 74. -/
private def exempt (q : Causal) : Bool :=
  q.inputLayer == .simple &&
    ([Root.paDrink, .dam, .ruc, .nrt, .vad, .vasDwell, .dhet].contains q.verb.root ||
     ([Root.yam, .yas].contains q.verb.root && q.verb.preverbs.head? == some .aang) ||
     (q.verb.root == .muh && q.verb.preverbs.head? == some .pari))

def exceptions (q : Causal) : Bool :=
  (semanticGround q || roleGround q) && exempt q && permits q.verb.test .cancel [.parasmai]

def restricted (v : Verb) : Prop :=
  v.root = .paDrink ∨ v.root = .dam ∨ v.root = .ruc ∨ v.root = .nrt ∨
  v.root = .vad ∨ v.root = .vasDwell ∨ v.root = .dhet ∨
  ((v.root = .yam ∨ v.root = .yas) ∧ ∃ tail, v.preverbs = .aang :: tail) ∨
  (v.root = .muh ∧ ∃ tail, v.preverbs = .pari :: tail)

def exceptionSpec (q : Causal) : Prop :=
  (SemanticCause q ∨ RoleCause q) ∧ q.inputLayer = .simple ∧
    restricted q.verb ∧ vetoP q.verb.test

-- coverage: 1.3.89 | exactExceptions | Veto the two preceding active grants for the specified nine inputs and supplementary dheṭ, preserving the prefix restrictions.
-- reading: 1.3.89 | exactExceptions | Kāśikā with the dheṭ supplement and Nyāsa's homonym distinctions, leaving ordinary benefit and default rules intact | Root and upasargas, layers, input meaning and roles, construction and proposed veto | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactExceptions : RuleExact "1.3.89" exceptions exceptionSpec := by
  constructor
  · intro q
    simp [exceptions, noP_iff, semantic_iff, role_iff, exempt, exceptionSpec, restricted,
      first_iff, or_assoc, and_assoc]
  · exact ⟨{causing .paDrink {p with force := .cancel} with sense := .ingestion}, by decide⟩
  · exact ⟨{causing .paProtect {p with force := .cancel} with sentient := [0]}, by decide⟩

/-! ## Initial it designation

Kāśikā 1.3.7 separates the two stop classes from 1.3.6 for the sake
of irregularities. We take the effective designation, so the aspirates
ch, jh, ṭh and ḍh reserved for special substitutions are not markers.
See Nyāsa at https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.7.htm
and the explanation at https://ashtadhyayi-lite.github.io/sutra/1.3.7.html .

The individual lexical exceptions are for affixes taught in this
Aṣṭādhyāyī. In addition to cuñcup and caṇap (5.2.26) and ṭīṭañ
(5.2.31 in the pinned text), include jāhac (5.2.24), caraṭ
(5.3.53) and jātīyar (5.3.69), whose initials are retained:
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.24.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.53.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.69.htm
The test concerns the original citation. Only the index and identity of
the marked sound are returned here, before deletion under 1.3.9.
-/

inductive Affix where
  | cuncup | canap | titany | jahac | carat | jatiyar | other
  deriving DecidableEq, Repr

inductive UnitKind where
  | affix (key : Affix) | root | augment | other
  deriving DecidableEq, Repr

structure MarkQuery where
  unitKind : UnitKind
  upadesa : Bool
  sounds : List Sound
  index : Nat
  proposed : Sound
  deriving Repr

private def stopClass (x : Sound) : Bool :=
  [Sound.c, .ch, .j, .jh, .«ñ», .«ṭ», .«ṭh», .«ḍ», .«ḍh», .«ṇ»].contains x

private def reserved (x : Sound) : Bool :=
  [Sound.ch, .jh, .«ṭh», .«ḍh»].contains x

private def ordinaryAffix (key : Affix) :=
  ![Affix.cuncup,.canap,.titany,.jahac,.carat,.jatiyar].contains key

private def markerSound (x : Sound) := stopClass x && !reserved x

def markInitial (q : MarkQuery) : Option (Nat × Sound) :=
  match q.upadesa, q.unitKind, q.sounds.head? with
  | true, .affix key, some x =>
    if ordinaryAffix key && markerSound x then some (0,x) else none
  | _, _, _ => none

def markRun (q : MarkQuery) : Bool :=
  markInitial q == some (q.index,q.proposed)

def markSpec (q : MarkQuery) : Prop :=
  q.upadesa ∧ q.unitKind = .affix .other ∧ q.index = 0 ∧
    (∃ rest, q.sounds = q.proposed :: rest) ∧
    (q.proposed = .c ∨ q.proposed = .j ∨ q.proposed = .«ñ» ∨
     q.proposed = .«ṭ» ∨ q.proposed = .«ḍ» ∨ q.proposed = .«ṇ»)

private theorem stops (x : Sound) :
    markerSound x = true ↔
    x = .c ∨ x = .j ∨ x = .«ñ» ∨ x = .«ṭ» ∨ x = .«ḍ» ∨ x = .«ṇ» := by
  cases x <;> decide

private theorem ordinary (key : Affix) :
    ordinaryAffix key = true ↔
    key = .other := by cases key <;> decide

-- coverage: 1.3.7 | exactCutu | Mark precisely the initial palatal or retroflex stop of a taught affix, accounting for reserved aspirates and lexical exceptions.
-- reading: 1.3.7 | exactCutu | Kāśikā with Nyāsa on special substitutions and anityatva, retaining the six individual affix initials documented above | Upadeśa status, taught unit with affix identity, original sounds and proposed marker occurrence | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactCutu : RuleExact "1.3.7" markRun markSpec := by
  constructor
  · rintro ⟨k,u,xs,i,x⟩
    cases u <;> cases k <;> simp [markRun, markInitial, markSpec]
    cases xs with
    | nil => simp
    | cons hd ys =>
      by_cases h : hd = x
      · simp [h, stops, ordinary, @eq_comm Nat 0 i, and_comm, and_assoc, and_left_comm]
      · simp [h, Ne.symm h]
  · exact ⟨⟨.affix .other,true,[.j,.a,.s],0,.j⟩,by decide⟩
  · exact ⟨⟨.affix .carat,true,[.c,.a,.r,.a,.«ṭ»],0,.c⟩,by decide⟩

end Panini.Certified.RemainingVoices
