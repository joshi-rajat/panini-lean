import Panini.RuleExact
import Panini.Batch.B016
import Panini.Batch.B017

/-!
# From an analyzed action to the licensed series of l substitutes

The scope is an individual ground of pada selection. A positive answer
licenses the proposed *series*. No claim about which tense can use each
individual substitute or how to inflect it follows from pada selection.
The executable produces one or both series, then looks up the candidate
in B017. The specifications classify both the nine-place finite series
and the two pairs of nonfinite l substitutes independently. A negative
answer leaves other local grounds available. There is no inference of
parasmaipada simply by failure of a local middle test.

We require a true agent construction, following Kāśikā on 1.3.78 and 80.
The lexical inputs distinguish the roots named in each rule from their
homonyms. A simple root and a derived base containing it are different.
The base of a ṇic derivative can itself be complex, represented by other
when the named lexical keys do not apply. The marks are the it features
of the current dhātu, including its accentual markers. The rules do not
select a stem by looking inside a derivative without specific warrant.

Kāśikā on 1.3.17 for augment transparency, and on the individual rules
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
Kāśikā on 1.4.99–100 for the membership of the two series
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/04/
-/

namespace Panini.Certified.ActiveChoice
open Batch
open B016 (Word)
open B017 (LaSubstitute Pada)

/-- The dyutādi block of the unaccented Dhātupāṭha, bhvādi 1.842–866,
including the separately numbered alternative kṣvid and bhraṃś readings.
The entries through srambh are dyut, śvit, mid, svid, kṣvid, ruc,
ghuṭ, ruṭ, luṭ, luṭh, uṭh, śubh, kṣubh, nabh, tubh, sraṃs, dhvaṃs,
bhraṃs, bhraṃś and srambh. The sraṃs, śraṃs and śraṃś readings
under 1.857 use the same key.
Kṛp is the kḷp of 1.3.93. The five final entries are the vṛt group.
https://sanskritdocuments.org/doc_z_misc_major_works/dhatupatha.html -/
inductive Dyut where
  | dyut | svit | mid | svid | ksvid | ruc | ghut | rut | lut | luth | uth
  | subh | ksubh | nabh | tubh | srams | dhvams | bhrams | bhramsh | srambh
  | vrt | vrdh | srdh | syand | krp
  deriving DecidableEq, Repr

inductive Root where
  | yuj | ksnu | bhujRudh | bhujTud | bhi | smi | grdh | vanc | liDiv | liKry
  | kr | vad | yam | jna | ksip | vah | mrs | ram | group (d : Dyut) | other
  deriving DecidableEq, Repr

inductive Stem where
  | plain (r : Root) | nic (base : Root) | kyas | other
  deriving DecidableEq, Repr

inductive Marker where
  | svarita | nya | other
  deriving DecidableEq, Repr

inductive Use where
  | agent | patient | process | karmaKartari
  deriving DecidableEq, Repr

inductive Meaning where
  | employRitualVessels | protect | deceive | honour | humble | text | other
  deriving DecidableEq, Repr

inductive Response where
  | fear | wonder
  deriving DecidableEq, Repr

/-- Words already analyzed for their link to an action, semantic
roles (including unspoken objects), readings, and result descriptions.
Preverbs are ordered nearest to the base first. Verbal augments are
internal to the base. Relational particles are distinct. An occurrence
identifies a token of the action, so duplicate reports are harmless.
A cue is a heard upapada indicating who gets a particular result.
Mithyā denotes the nearby word itself. Other readings are carried as
independent semantic features. -/
inductive Fact where
  | preverb (w : Word) | particle (w : Word) | mithya
  | object (referent : Nat) | occasion (token : Nat)
  | sense (m : Meaning) | response (kind : Response) (source : Nat)
  | principal (result recipient : Nat) | incidental (result recipient : Nat)
  | cue (result recipient : Nat)
  deriving DecidableEq, Repr

inductive Next where
  | lung | sya | san | lut | other
  deriving DecidableEq, Repr

structure Query where
  stem : Stem
  use : Use := .agent
  actor : Nat := 1
  event : Nat := 0
  facts : List (Nat × Fact) := []
  marks : List Marker := []
  next : Next := .other
  candidate : LaSubstitute := .ting 9
  deriving Repr

/-! ## Shared operations -/

def Middle (q : Query) : Prop := q.use = .agent ∧
  ((∃ i, q.candidate = .ting i ∧ 9 ≤ i.val) ∨ q.candidate = .sanac ∨ q.candidate = .kanac)

def Active (q : Query) : Prop := q.use = .agent ∧
  ((∃ i, q.candidate = .ting i ∧ i.val < 9) ∨ q.candidate = .satr ∨ q.candidate = .kvasu)

def select (domain : Query → Bool) (series : List Pada) (q : Query) : List Pada :=
  if domain q && decide (q.use = .agent) then series else []

def accepts (domain : Query → Bool) (series : List Pada) (q : Query) : Bool :=
  decide (B017.pada q.candidate ∈ select domain series q)

def middle (test : Query → Bool) := accepts test [.atmane]
def active (test : Query → Bool) := accepts test [.parasmai]
def both (test : Query → Bool) := accepts test [.parasmai, .atmane]

private theorem accepts_iff (f : Query → Bool) (ps : List Pada) (q : Query) :
    accepts f ps q = true ↔
      f q = true ∧ q.use = .agent ∧ B017.pada q.candidate ∈ ps := by
  by_cases hf : f q = true <;> by_cases ha : q.use = .agent <;>
    simp [accepts, select, hf, ha]

private theorem middle_iff (f : Query → Bool) (q : Query) :
    middle f q = true ↔ f q = true ∧ Middle q := by
  rw [middle, accepts_iff]
  unfold Middle
  cases q.candidate <;> simp [B017.pada]

private theorem active_iff (f : Query → Bool) (q : Query) :
    active f q = true ↔ f q = true ∧ Active q := by
  rw [active, accepts_iff]
  unfold Active
  cases q.candidate <;> simp [B017.pada]

private theorem both_iff (f : Query → Bool) (q : Query) :
    both f q = true ↔ f q = true ∧ (Active q ∨ Middle q) := by
  rw [both, accepts_iff, and_or_left, ← active_iff, ← middle_iff]
  simp [active, middle, accepts_iff, and_or_left]

def Has (q : Query) (f : Fact) : Prop := (q.event, f) ∈ q.facts

def ledger (q : Query) : List Fact :=
  q.facts.filterMap fun (e, f) => if e = q.event then some f else none

private theorem linked (q : Query) (f : Fact) : f ∈ ledger q ↔ Has q f := by
  rw [ledger, List.mem_filterMap, Has]
  constructor
  · rintro ⟨⟨e,g⟩, hm, he⟩
    by_cases h : e = q.event
    · simp [h] at he
      subst e g
      exact hm
    · simp [h] at he
  · intro h
    exact ⟨(q.event,f), h, by simp⟩

def scan : List Fact → Option Word
  | [] => none
  | .preverb w :: _ => some w
  | _ :: fs => scan fs

/-- The preverb in question must be the nearest one modifying this
predicate. Arbitrary other facts in front of it do not intervene. -/
def First (fs : List Fact) (w : Word) : Prop :=
  ∃ front rest, fs = front ++ .preverb w :: rest ∧
    ∀ u, Fact.preverb u ∉ front

private theorem scan_iff (fs : List Fact) (w : Word) :
    scan fs = some w ↔ First fs w := by
  constructor
  · induction fs with
    | nil => simp [scan]
    | cons f fs ih =>
      intro h
      by_cases hp : ∃ u, f = .preverb u
      · obtain ⟨u,rfl⟩ := hp
        have he : u = w := Option.some.inj h
        subst u
        exact ⟨[], fs, rfl, by simp⟩
      · have hs : scan (f :: fs) = scan fs := by cases f <;> simp_all [scan]
        obtain ⟨front, rest, he, hh⟩ := ih (hs.symm.trans h)
        refine ⟨f :: front, rest, by rw [he]; rfl, fun u hu => ?_⟩
        rcases List.mem_cons.mp hu with rfl | h'
        · exact hp ⟨u,rfl⟩
        · exact hh u h'
  · rintro ⟨front,rest,rfl,hf⟩
    induction front with
    | nil => rfl
    | cons f fs ih =>
      have hs := ih (fun u h => hf u (List.mem_cons_of_mem _ h))
      cases f with
      | preverb u => exact False.elim (hf u List.mem_cons_self)
      | _ => exact hs

def Before (q : Query) (w : Word) : Prop := First (ledger q) w

def follows (q : Query) (ws : List Word) : Bool :=
  ws.any fun w => decide (scan (ledger q) = some w)

private theorem follows_iff (q : Query) (ws : List Word) :
    follows q ws = true ↔ ∃ w ∈ ws, Before q w := by
  simp [follows, List.any_eq_true, scan_iff, Before]


/-! ## Three independent middle grounds

Here and below, the comment that a provision is useful outside the
agent-benefit reading does not impose a prohibition on coexisting
grounds. For yuj we take the two preverbs of the sūtra itself. The
vārttika extending the prefix class is a separate prescription.
The restriction concerns employing sacrificial vessels. Mere
presence of such an object in an unrelated action has no effect.
-/

def harness (q : Query) :=
  decide (q.stem = .plain .yuj) && follows q [.pra, .upa] &&
    !decide (Fact.sense .employRitualVessels ∈ ledger q)

def Harnessing (q : Query) : Prop :=
  q.stem = .plain .yuj ∧ (Before q .pra ∨ Before q .upa) ∧
    ¬ Has q (.sense .employRitualVessels) ∧ Middle q

-- coverage: 1.3.64 | exactHarness | Pra or upa with yuj selects the middle outside the use of sacrificial vessels.
-- reading: 1.3.64 | exactHarness | Kāśikā on yujir yoge, with the two prefixes of the sūtra and no separate vārttika extension | Lexical entry, verbal modifiers and analyzed use of the event | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactHarness : RuleExact "1.3.64" (middle harness) Harnessing := by
  constructor
  · intro q
    simp [middle_iff, harness, follows_iff, linked, Harnessing, or_and_right, exists_or, and_assoc]
  · exact ⟨{stem := .plain .yuj, facts := [(0,.preverb .upa)]}, by decide⟩
  · exact ⟨{stem := .plain .yuj,
            facts := [(0,.preverb .pra),(0,.sense .employRitualVessels)]}, by decide⟩

def whet (q : Query) := decide (q.stem = .plain .ksnu) && follows q [.sam]

def Sharpening (q : Query) : Prop := q.stem = .plain .ksnu ∧ Before q .sam ∧ Middle q

-- coverage: 1.3.65 | exactWhet | Sam before kṣṇu selects the middle at any valency.
-- reading: 1.3.65 | exactWhet | Kāśikā on kṣṇu tejane expressly avoids the intransitivity condition of 1.3.29 | Root, preverb status and construction | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactWhet : RuleExact "1.3.65" (middle whet) Sharpening := by
  constructor
  · intro q
    simp [middle_iff, whet, follows_iff, Sharpening, and_assoc]
  · exact ⟨{stem := .plain .ksnu, facts := [(0,.object 7),(0,.preverb .sam)]}, by decide⟩
  · exact ⟨{stem := .plain .ksnu, facts := [(0,.particle .sam)]}, by decide⟩

def useBhuj (q : Query) :=
  decide (q.stem = .plain .bhujRudh) && !decide (Fact.sense .protect ∈ ledger q)

def NonProtective (q : Query) : Prop :=
  q.stem = .plain .bhujRudh ∧ ¬ Has q (.sense .protect) ∧ Middle q

-- coverage: 1.3.66 | exactBhuj | Rudhādi bhuj selects the middle in every reading other than protection.
-- reading: 1.3.66 | exactBhuj | Kāśikā takes avana as pālana and excludes the tudādi bending homonym | Root identity and event semantics | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactBhuj : RuleExact "1.3.66" (middle useBhuj) NonProtective := by
  constructor
  · intro q
    simp [middle_iff, useBhuj, NonProtective, linked, and_assoc]
  · exact ⟨{stem := .plain .bhujRudh, facts := [(0,.sense .other)]}, by decide⟩
  · exact ⟨{stem := .plain .bhujTud}, by decide⟩

/-! ## The ṇic context carried from 1.3.67

A response's source is the immediate object of fear or wonder.
An instrument used by a causer can itself be that source.
Pralambhana is misleading another
by announcing a false outcome. Sammānana is honouring, śālīnīkaraṇa
is abasement. The last two meanings supplement the deception reading
carried into 70 by ca. -/

def response (q : Query) : Bool :=
  (ledger q).any fun f =>
    match f with
    | .response .fear who => decide (q.stem = .nic .bhi ∧ who = q.actor)
    | .response .wonder who => decide (q.stem = .nic .smi ∧ who = q.actor)
    | _ => false

def FromCauser (q : Query) : Prop :=
  ((q.stem = .nic .bhi ∧ Has q (.response .fear q.actor)) ∨
   (q.stem = .nic .smi ∧ Has q (.response .wonder q.actor))) ∧ Middle q

-- coverage: 1.3.68 | exactResponse | A ṇic derivative of bhī or smi takes the middle when fear or wonder respectively comes from the causer.
-- reading: 1.3.68 | exactResponse | Kāśikā includes wonder by implication and distinguishes the causer from an instrument | Causative base, causer identity, response type and its immediate source | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactResponse : RuleExact "1.3.68" (middle response) FromCauser := by
  constructor
  · intro q
    rw [middle_iff, FromCauser]
    apply and_congr_left
    intro _
    simp only [response, List.any_eq_true, linked]
    constructor
    · rintro ⟨f, hf, h⟩
      cases f with
      | response kind who =>
        cases kind with
        | fear =>
          obtain ⟨hr, rfl⟩ := of_decide_eq_true h
          exact Or.inl ⟨hr, hf⟩
        | wonder =>
          obtain ⟨hr, rfl⟩ := of_decide_eq_true h
          exact Or.inr ⟨hr, hf⟩
      | _ => contradiction
    · rintro (⟨h,hf⟩ | ⟨h,hf⟩)
      · exact ⟨_, hf, decide_eq_true ⟨h,rfl⟩⟩
      · exact ⟨_, hf, decide_eq_true ⟨h,rfl⟩⟩
  · exact ⟨{stem := .nic .smi, facts := [(0,.response .wonder 1)]}, by decide⟩
  · exact ⟨{stem := .nic .bhi, facts := [(0,.response .fear 4)]}, by decide⟩

def causativeOf (q : Query) (rs : List Root) : Bool :=
  match q.stem with
  | .nic r => decide (r ∈ rs)
  | _ => false

private theorem causative_iff (q : Query) (rs : List Root) :
    causativeOf q rs = true ↔ ∃ r ∈ rs, q.stem = .nic r := by
  unfold causativeOf
  cases q.stem <;> simp

def deceit (q : Query) :=
  causativeOf q [.grdh,.vanc] && decide (Fact.sense .deceive ∈ ledger q)

def Deception (q : Query) : Prop :=
  (q.stem = .nic .grdh ∨ q.stem = .nic .vanc) ∧ Has q (.sense .deceive) ∧ Middle q

-- coverage: 1.3.69 | exactDeceit | Ṇic after gṛdh or vañc gives the middle in deception.
-- reading: 1.3.69 | exactDeceit | Kāśikā on gṛdhu abhikāṅkṣāyām and vañcu gatau with pralambhana as misrepresentation of an outcome | Lexical identities, derivational stage and intent of the action | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactDeceit : RuleExact "1.3.69" (middle deceit) Deception := by
  constructor
  · intro q
    simp [middle_iff, deceit, causative_iff, linked, Deception, or_and_right, exists_or, and_assoc]
  · exact ⟨{stem := .nic .grdh, facts := [(0,.sense .deceive)]}, by decide⟩
  · exact ⟨{stem := .nic .vanc, facts := [(1,.sense .deceive)]}, by decide⟩

def affect (q : Query) :=
  causativeOf q [.liDiv,.liKry] &&
    [Meaning.honour,.humble,.deceive].any fun m => decide (Fact.sense m ∈ ledger q)

def ThreeLi (q : Query) : Prop :=
  (q.stem = .nic .liDiv ∨ q.stem = .nic .liKry) ∧
  (Has q (.sense .honour) ∨ Has q (.sense .humble) ∨ Has q (.sense .deceive)) ∧ Middle q

-- coverage: 1.3.70 | exactLi | Both lī entries take the middle with ṇic in honouring, abasement or deception.
-- reading: 1.3.70 | exactLi | Kāśikā includes divādi līṅ and kryādi lī, retaining pralambhana alongside both new senses | Root, derivation and semantic event analysis | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactLi : RuleExact "1.3.70" (middle affect) ThreeLi := by
  constructor
  · intro q
    simp [middle_iff, affect, causative_iff, linked, ThreeLi, or_and_right, exists_or, and_assoc]
  · exact ⟨{stem := .nic .liKry, facts := [(0,.sense .deceive)]}, by decide⟩
  · exact ⟨{stem := .plain .liDiv, facts := [(0,.sense .honour)]}, by decide⟩

def repetitions (q : Query) := (ledger q).filterMap fun
  | .occasion i => some i
  | _ => none

private theorem repetition_iff (q : Query) (i : Nat) :
    i ∈ repetitions q ↔ Has q (.occasion i) := by
  rw [repetitions, List.mem_filterMap]
  constructor
  · rintro ⟨f, hf, he⟩
    cases f <;> simp at he
    subst_vars
    exact (linked ..).mp hf
  · exact fun h => ⟨_, (linked ..).mpr h, rfl⟩

def repeatWrong (q : Query) :=
  decide (q.stem = .nic .kr) && decide (Fact.mithya ∈ ledger q) &&
    (repetitions q).any fun i => (repetitions q).any fun j => decide (i ≠ j)

def WrongAgain (q : Query) : Prop :=
  q.stem = .nic .kr ∧ Has q .mithya ∧
    (∃ i, Has q (.occasion i) ∧ ∃ j, Has q (.occasion j) ∧ i ≠ j) ∧ Middle q

-- coverage: 1.3.71 | exactRepetition | Causative kṛñ with mithyā gives the middle only with repeated action.
-- reading: 1.3.71 | exactRepetition | Kāśikā takes abhyāsa as doing more than once, independent of how many reports mention an occurrence | Ṇic input, heard upapada and distinct occasion identities of this action | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactRepetition : RuleExact "1.3.71" (middle repeatWrong) WrongAgain := by
  constructor
  · intro q
    simp [middle_iff, repeatWrong, linked, repetition_iff, WrongAgain, List.any_eq_true, and_assoc]
  · exact ⟨{stem := .nic .kr, facts := [(0,.mithya),(0,.occasion 3),(0,.occasion 5)]}, by decide⟩
  · exact ⟨{stem := .nic .kr, facts := [(0,.mithya),(0,.occasion 3),(0,.occasion 3)]}, by decide⟩


/-! ## The shared principal-result condition of 72–77

A purpose of the act and a fee incidentally received for performing
it are separate facts. Results have identifiers so an explicit word
about a different result cannot move the current use into 77.
Kāśikā 77 distinguishes the verbal indication in the preceding five
rules from indication by a nearby word. We model the former as the
default when the intended principal result is for the agent and the
latter indication is absent. The additional option under 77 is local
to these five grounds. It does not suspend an independent obligation.

At 75, grantha denotes a use about a text. The special utility of āṅ
is in transitive uses since 1.3.28 already covers intransitives.
We test the wording of 75 itself, before taking that overlap into account.
-/

def benefits (q : Query) : List Nat :=
  (ledger q).filterMap fun
  | .principal x who => if who = q.actor then some x else none
  | _ => none

private theorem benefits_iff (q : Query) (x : Nat) :
    x ∈ benefits q ↔ Has q (.principal x q.actor) := by
  rw [benefits, List.mem_filterMap]
  constructor
  · rintro ⟨f, hf, he⟩
    cases f with
    | principal i who =>
      by_cases ha : who = q.actor
      · simp [ha] at he
        subst i who
        exact (linked ..).mp hf
      · simp [ha] at he
    | _ => contradiction
  · exact fun h => ⟨_, (linked ..).mpr h, by simp⟩

inductive Signal where
  | absent | verbal | byWord
  deriving Repr, DecidableEq

def signal (q : Query) : Signal :=
  let xs := benefits q
  if xs.any fun x => decide (Fact.cue x q.actor ∈ ledger q) then .byWord
  else if xs.isEmpty then .absent else .verbal

def WordEvidence (q : Query) : Prop :=
  ∃ x, Has q (.principal x q.actor) ∧ Has q (.cue x q.actor)

def VerbEvidence (q : Query) : Prop :=
  (∃ x, Has q (.principal x q.actor)) ∧ ¬ WordEvidence q

private theorem byWord_iff (q : Query) : signal q = .byWord ↔ WordEvidence q := by
  unfold signal
  simp only [List.any_eq_true, decide_eq_true_eq, linked, benefits_iff, WordEvidence]
  split
  · simp_all [linked, benefits_iff]
  · split <;> simp_all [linked, benefits_iff]

private theorem verbal_iff (q : Query) : signal q = .verbal ↔ VerbEvidence q := by
  have h : (∃ x, Has q (.principal x q.actor)) ↔ benefits q ≠ [] := by
    simp only [← benefits_iff]
    cases benefits q <;> simp
  unfold signal VerbEvidence
  rw [h]
  simp only [List.any_eq_true, decide_eq_true_eq, linked, benefits_iff, WordEvidence]
  split
  · simp_all [linked, benefits_iff]
  · simp_all [linked, benefits_iff]

def benefitMiddle (ground : Query → Bool) :=
  middle fun q => ground q && decide (signal q = .verbal)

private theorem benefit_iff (ground : Query → Bool) (q : Query) :
    benefitMiddle ground q = true ↔ ground q = true ∧ VerbEvidence q ∧ Middle q := by
  simp [benefitMiddle, middle_iff, verbal_iff, and_assoc]

def marked (q : Query) := q.marks.any fun m => decide (m ∈ [Marker.svarita, .nya])

def MarkedBase (q : Query) : Prop := Marker.svarita ∈ q.marks ∨ Marker.nya ∈ q.marks

private theorem marked_iff (q : Query) : marked q = true ↔ MarkedBase q := by
  simp [marked, List.any_eq_true, MarkedBase, and_or_left, exists_or]

def ForActor (ground : Query → Prop) (q : Query) : Prop :=
  ground q ∧ VerbEvidence q ∧ Middle q

-- coverage: 1.3.72 | exactMarked | Any svaritet or ñit dhātu selects the middle for its agent's principal result in the verbal indication branch.
-- reading: 1.3.72 | exactMarked | Kāśikā distinguishes principal fruit from compensation, leaving word indication for 77 | Markers of the current dhātu, agent, principal result recipients and upapada analysis | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactMarked : RuleExact "1.3.72" (benefitMiddle marked) (ForActor MarkedBase) := by
  constructor
  · intro q
    rw [benefit_iff, marked_iff, ForActor]
  · exact ⟨{stem := .plain .kr, marks := [.nya], facts := [(0,.principal 7 1)]}, by decide⟩
  · exact ⟨{stem := .plain .kr, marks := [.nya],
            facts := [(0,.principal 7 2),(0,.incidental 8 1)]}, by decide⟩

def apaVad (q : Query) := decide (q.stem = .plain .vad) && follows q [.apa]
def ApaVad (q : Query) : Prop := q.stem = .plain .vad ∧ Before q .apa

private theorem apa_iff (q : Query) : apaVad q = true ↔ ApaVad q := by
  simp [apaVad, ApaVad, follows_iff]

-- coverage: 1.3.73 | exactApa | Apa with vad gives the middle when the action's verbal indication directs its principal result to the agent.
-- reading: 1.3.73 | exactApa | Kāśikā carries the fruit condition of 72 without the marker restriction | Verbal chain, lexical identity, actor and result indications | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactApa : RuleExact "1.3.73" (benefitMiddle apaVad) (ForActor ApaVad) := by
  constructor
  · intro q
    rw [benefit_iff, apa_iff, ForActor]
  · exact ⟨{stem := .plain .vad, facts := [(0,.preverb .apa),(0,.principal 2 1)]}, by decide⟩
  · exact ⟨{stem := .plain .vad, facts := [(0,.preverb .apa),(0,.principal 2 3)]}, by decide⟩

def hasNic (q : Query) := match q.stem with
  | .nic _ => true
  | _ => false

def NicBase (q : Query) : Prop := ∃ r, q.stem = .nic r

private theorem nic_iff (q : Query) : hasNic q = true ↔ NicBase q := by
  unfold hasNic NicBase
  cases q.stem <;> simp

-- coverage: 1.3.74 | exactNic | Every ṇic-final base enters the principal-result middle rule, prior to later exceptions.
-- reading: 1.3.74 | exactNic | Kāśikā on ṇijanta with agent-directed principal fruit, reserving explicit upapadas for 77 | Current outer suffix, actor and result analysis, including bases outside the lexical rules | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactNic : RuleExact "1.3.74" (benefitMiddle hasNic) (ForActor NicBase) := by
  constructor
  · intro q
    rw [benefit_iff, nic_iff, ForActor]
  · exact ⟨{stem := .nic .other, facts := [(0,.principal 2 1)]}, by decide⟩
  · exact ⟨{stem := .nic .other, facts := [(0,.principal 2 3),(0,.incidental 7 1)]}, by decide⟩

def control (q : Query) :=
  decide (q.stem = .plain .yam) && follows q [.sam,.ut,.aang] &&
    !decide (Fact.sense .text ∈ ledger q)

def Control (q : Query) : Prop :=
  q.stem = .plain .yam ∧ (Before q .sam ∨ Before q .ut ∨ Before q .aang) ∧
    ¬ Has q (.sense .text)

private theorem control_iff (q : Query) : control q = true ↔ Control q := by
  simp [control, Control, follows_iff, linked, or_and_right, exists_or, and_assoc]

-- coverage: 1.3.75 | exactYam | Sam, ud or āṅ with yam qualify for the verbal benefit grant outside the grantha domain.
-- reading: 1.3.75 | exactYam | Kāśikā on agranthe with principal fruit for the agent, prior to combining independent grants | Preverbs, subject matter, lexical yam and result indications | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactYam : RuleExact "1.3.75" (benefitMiddle control) (ForActor Control) := by
  constructor
  · intro q
    rw [benefit_iff, control_iff, ForActor]
  · exact ⟨{stem := .plain .yam, facts := [(0,.preverb .sam),(0,.principal 2 1)]}, by decide⟩
  · exact ⟨{stem := .plain .yam,
            facts := [(0,.preverb .ut),(0,.sense .text),(0,.principal 2 1)]}, by decide⟩

def unprefixed (q : Query) :=
  decide (q.stem = .plain .jna) && (scan (ledger q)).isNone

def Bare (q : Query) : Prop := q.stem = .plain .jna ∧ ¬ ∃ w, Before q w

private theorem bare_iff (q : Query) : unprefixed q = true ↔ Bare q := by
  unfold unprefixed Bare Before
  simp only [← scan_iff]
  cases scan (ledger q) <;> simp

-- coverage: 1.3.76 | exactJna | Unprefixed jñā enters the middle grant under verbal indication of agent benefit.
-- reading: 1.3.76 | exactJna | Kāśikā excludes all upasargas, independently of the intransitive jñā rule | Parsed jānāti, verbal modifiers, agent and result indications | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactJna : RuleExact "1.3.76" (benefitMiddle unprefixed) (ForActor Bare) := by
  constructor
  · intro q
    rw [benefit_iff, bare_iff, ForActor]
  · exact ⟨{stem := .plain .jna, facts := [(0,.principal 2 1),(1,.preverb .pra)]}, by decide⟩
  · exact ⟨{stem := .plain .jna, facts := [(0,.principal 2 1),(0,.preverb .pra)]}, by decide⟩

def five (q : Query) := marked q || apaVad q || hasNic q || control q || unprefixed q

def explicitWord (q : Query) := five q && decide (signal q = .byWord)

def Explicit (q : Query) : Prop :=
  (MarkedBase q ∨ ApaVad q ∨ NicBase q ∨ Control q ∨ Bare q) ∧
    WordEvidence q ∧ (Active q ∨ Middle q)

-- coverage: 1.3.77 | exactWord | The two-series option applies to the five preceding domains with a spoken indication of the same principal result for that actor.
-- reading: 1.3.77 | exactWord | Kāśikā limits the alternative to the preceding five provisions, with another nearby word giving the indication | Disambiguated stem, markers, preverbs, linked spoken word, principal fruit and beneficiary identities | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactWord : RuleExact "1.3.77" (both explicitWord) Explicit := by
  constructor
  · intro q
    simp [both_iff, explicitWord, five, marked_iff, apa_iff, nic_iff, control_iff,
      bare_iff, byWord_iff, Explicit, or_assoc, and_assoc]
  · exact ⟨{stem := .nic .kr, facts := [(0,.cue 8 1),(0,.principal 8 1)],
            candidate := .ting 0}, by decide⟩
  · exact ⟨{stem := .nic .kr, facts := [(0,.cue 6 1),(0,.principal 8 1)],
            candidate := .ting 0}, by decide⟩

theorem separateIndications (q : Query) (f : Query → Bool)
    (h : benefitMiddle f q = true) : both explicitWord q = false := by
  have hn := ((benefit_iff ..).mp h).2.1.2
  cases ht : both explicitWord q with
  | false => rfl
  | true => exact False.elim (hn (((exactWord.iff_spec q).mp ht).2.1))


/-! ## Parasmaipada despite a competing middle grant

These are direct prescriptions in the agent domain, so no test of
the principal fruit is made here. Thus the result holds even when
the middle would already follow from 72 or from a special sense.
For ram, 84 is the initial positive rule with upa, and 85 reopens
the choice only within its intransitive branch. Transitive upa-ram
with implied causation still has the plain stem at this stage. -/

def prefixed (r : Root) (ps : List Word) (q : Query) : Bool :=
  match q.stem with
  | .plain name => decide (name = r) && follows q ps
  | _ => false

private theorem prefixed_iff (r : Root) (ps : List Word) (q : Query) :
    prefixed r ps q = true ↔ q.stem = .plain r ∧ ∃ p ∈ ps, Before q p := by
  unfold prefixed
  cases q.stem <;> simp [follows_iff]

def Doing (q : Query) : Prop :=
  q.stem = .plain .kr ∧ (Before q .anu ∨ Before q .para) ∧ Active q

-- coverage: 1.3.79 | exactDoing | Anu or parā before kṛñ selects the active series even with agent benefit or a gandhana sense.
-- reading: 1.3.79 | exactDoing | Kāśikā as an exception to 1.3.32 and 72, with the repeated agent condition of 78 | Kṛñ identity, preverb scope, construction and candidate substitute | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactDoing : RuleExact "1.3.79" (active (prefixed .kr [.anu,.para])) Doing := by
  constructor
  · intro q
    simp [active_iff, prefixed_iff, Doing, or_and_right, exists_or, and_assoc]
  · exact ⟨{stem := .plain .kr, marks := [.nya], candidate := .ting 0,
            facts := [(0,.preverb .anu),(0,.principal 5 1)]}, by decide⟩
  · exact ⟨{stem := .plain .kr, marks := [.nya], candidate := .ting 9,
            facts := [(0,.preverb .anu),(0,.principal 5 1)]}, by decide⟩

def Throwing (q : Query) : Prop :=
  q.stem = .plain .ksip ∧ (Before q .abhi ∨ Before q .prati ∨ Before q .ati) ∧ Active q

-- coverage: 1.3.80 | exactThrow | Abhi, prati or ati with kṣip selects the active series for a genuine agent, excluding karmakartṛ.
-- reading: 1.3.80 | exactThrow | Kāśikā takes kṣip preraṇe and retains the second kartṛ requirement | Lexical identity, verbal chain, construction and proposed series member | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactThrow : RuleExact "1.3.80" (active (prefixed .ksip [.abhi,.prati,.ati])) Throwing := by
  constructor
  · intro q
    simp [active_iff, prefixed_iff, Throwing, or_and_right, exists_or, and_assoc]
  · exact ⟨{stem := .plain .ksip, facts := [(0,.preverb .abhi)], candidate := .ting 0}, by decide⟩
  · exact ⟨{stem := .plain .ksip, facts := [(0,.preverb .abhi)], candidate := .ting 0,
            use := .karmaKartari}, by decide⟩

def Carrying (q : Query) : Prop :=
  q.stem = .plain .vah ∧ Before q .pra ∧ Active q

-- coverage: 1.3.81 | exactCarry | Pra before vah gives the active series in the agent construction.
-- reading: 1.3.81 | exactCarry | Kāśikā on the svaritet root vah prāpaṇe, including agent-directed benefit | Lexical entry, nearest verbal modifier, construction and proposed l substitute | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactCarry : RuleExact "1.3.81" (active (prefixed .vah [.pra])) Carrying := by
  constructor
  · intro q
    simp [active_iff, prefixed_iff, Carrying, and_assoc]
  · exact ⟨{stem := .plain .vah, facts := [(0,.preverb .pra)], candidate := .ting 1}, by decide⟩
  · exact ⟨{stem := .plain .vah, facts := [(0,.preverb .aang)], candidate := .ting 1}, by decide⟩

def Endurance (q : Query) : Prop :=
  q.stem = .plain .mrs ∧ Before q .pari ∧ Active q

-- coverage: 1.3.82 | exactEndure | Pari with the root mṛṣ of endurance gives the active series.
-- reading: 1.3.82 | exactEndure | Kāśikā's first reading on mṛṣ titikṣāyām, excluding the alternative carrying vah from 81 | Divādi root, upasarga, construction and candidate substitute | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactEndure : RuleExact "1.3.82" (active (prefixed .mrs [.pari])) Endurance := by
  constructor
  · intro q
    simp [active_iff, prefixed_iff, Endurance, and_assoc]
  · exact ⟨{stem := .plain .mrs, facts := [(0,.preverb .pari)], candidate := .ting 2}, by decide⟩
  · exact ⟨{stem := .plain .vah, facts := [(0,.preverb .pari)], candidate := .ting 2}, by decide⟩

def fixedRam := prefixed .ram [.vi,.aang,.pari]
def upaRam := prefixed .ram [.upa]

def FixedRam (q : Query) : Prop :=
  q.stem = .plain .ram ∧ (Before q .vi ∨ Before q .aang ∨ Before q .pari) ∧ Active q

-- coverage: 1.3.83 | exactRam | Vi, āṅ and pari with ram require the active series without a valency condition.
-- reading: 1.3.83 | exactRam | Kāśikā on ramu krīḍāyām, overriding the ordinary middle independently of 85 | Root and identified preverb in the agent or contrasted constructions | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactRam : RuleExact "1.3.83" (active fixedRam) FixedRam := by
  constructor
  · intro q
    simp [active_iff, fixedRam, prefixed_iff, FixedRam, or_and_right, exists_or, and_assoc]
  · exact ⟨{stem := .plain .ram, facts := [(0,.preverb .vi)], candidate := .ting 0}, by decide⟩
  · exact ⟨{stem := .plain .ram, facts := [(0,.preverb .abhi)], candidate := .ting 0}, by decide⟩

def UpaRam (q : Query) : Prop := q.stem = .plain .ram ∧ Before q .upa ∧ Active q

-- coverage: 1.3.84 | exactUpa | Upa with plain ram supplies the active series before the intransitive option.
-- reading: 1.3.84 | exactUpa | Kāśikā on upāc ca, with implied causative meaning distinguished from overt ṇic | Stem identity, preverb and construction before 85 applies | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactUpa : RuleExact "1.3.84" (active upaRam) UpaRam := by
  constructor
  · intro q
    simp [active_iff, upaRam, prefixed_iff, UpaRam, and_assoc]
  · exact ⟨{stem := .plain .ram, facts := [(0,.preverb .upa),(0,.object 8)],
            candidate := .ting 0}, by decide⟩
  · exact ⟨{stem := .nic .ram, facts := [(0,.preverb .upa),(0,.object 8)],
            candidate := .ting 0}, by decide⟩

def objectIds (q : Query) : List Nat :=
  (ledger q).filterMap fun
    | .object i => some i
    | _ => none

private theorem object_iff (q : Query) (x : Nat) :
    x ∈ objectIds q ↔ Has q (.object x) := by
  rw [objectIds, List.mem_filterMap]
  constructor
  · rintro ⟨f,hf,he⟩
    cases f <;> simp at he
    subst_vars
    exact (linked ..).mp hf
  · exact fun h => ⟨_, (linked ..).mpr h, rfl⟩

private theorem empty_iff (q : Query) :
    (objectIds q).isEmpty = true ↔ ∀ x, ¬ Has q (.object x) := by
  simp only [← object_iff]
  cases objectIds q with
  | nil => simp
  | cons n ns =>
    refine iff_of_false (by simp) (fun h => h n List.mem_cons_self)

def reopen (q : Query) := upaRam q && (objectIds q).isEmpty

def IntransitiveRam (q : Query) : Prop :=
  q.stem = .plain .ram ∧ Before q .upa ∧ (∀ x, ¬ Has q (.object x)) ∧ (Active q ∨ Middle q)

-- coverage: 1.3.85 | exactReopen | Both series are licensed by this exception exactly for intransitive upa-ram in the agent construction.
-- reading: 1.3.85 | exactReopen | Kāśikā takes the option against 84 alone, with no effect on the three prefixes in 83 | Complete object roles including silent ones, lexical entry and preverb analysis | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactReopen : RuleExact "1.3.85" (both reopen) IntransitiveRam := by
  constructor
  · intro q
    simp only [both_iff, reopen, Bool.and_eq_true, empty_iff, upaRam, prefixed_iff]
    simp [IntransitiveRam, and_assoc]
  · exact ⟨{stem := .plain .ram, facts := [(0,.preverb .upa),(1,.object 8)]}, by decide⟩
  · exact ⟨{stem := .plain .ram, facts := [(0,.preverb .upa),(0,.object 8)]}, by decide⟩

/-- The eventual result of this block retains the active alternative
of 84 throughout, adding a middle branch exactly in the domain of 85. -/
def upaOutcomes (q : Query) :=
  if reopen q then select reopen [.parasmai,.atmane] q else select upaRam [.parasmai] q

theorem upaOutcomes_iff (q : Query) (p : Pada) :
    p ∈ upaOutcomes q ↔ q.use = .agent ∧ q.stem = .plain .ram ∧ Before q .upa ∧
      (p = .parasmai ∨ ∀ x, ¬ Has q (.object x)) := by
  have h : upaRam q = true ↔ q.stem = .plain .ram ∧ Before q .upa := by
    simp [upaRam, prefixed_iff]
  rw [← empty_iff]
  cases p <;> by_cases hu : upaRam q = true <;> by_cases ha : q.use = .agent <;>
    by_cases he : (objectIds q).isEmpty = true <;>
      simp [upaOutcomes, select, reopen, hu, ha, he, and_assoc] <;>
        first | exact h.mp hu | exact fun hr hb => hu (h.mpr ⟨hr,hb⟩)


/-! ## Independent two-series alternatives

These tests take a morphological environment supplied by the derivation.
Luṅ is the aorist. The sya environment covers both lṛṭ and lṛṅ.
San is the following desiderative suffix. Luṭ is the periphrastic
future, distinguished from sya. For 90 the apparent optional active
is explained as optional middle with the residual active when the
middle is declined. We test the two resulting choices. Elsewhere in
this group the option adds the active to an available middle.
-/

def nominal (q : Query) := match q.stem with
  | .kyas => true
  | _ => false

def NominalOption (q : Query) : Prop :=
  q.stem = .kyas ∧ (Active q ∨ Middle q)

-- coverage: 1.3.90 | exactNominal | Every kyaṣ-final dhātu permits both series in an agent construction.
-- reading: 1.3.90 | exactNominal | Kāśikā's optional middle and residual active for all licensed kyaṣ formations | Final suffix identity including its marker, construction and proposed l substitute | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactNominal : RuleExact "1.3.90" (both nominal) NominalOption := by
  constructor
  · intro q
    rw [both_iff, NominalOption]
    unfold nominal
    cases q.stem <;> simp
  · exact ⟨{stem := .kyas, candidate := .ting 0}, by decide⟩
  · exact ⟨{stem := .other, candidate := .ting 0}, by decide⟩

def block : List Dyut :=
  [.dyut,.svit,.mid,.svid,.ksvid,.ruc,.ghut,.rut,.lut,.luth,.uth,.subh,.ksubh,
   .nabh,.tubh,.srams,.dhvams,.bhrams,.bhramsh,.srambh,.vrt,.vrdh,.srdh,.syand,.krp]

def aorist (q : Query) :=
  match q.stem with
  | .plain (.group d) => decide (d ∈ block) && decide (q.next = Next.lung)
  | _ => false

def AoristOption (q : Query) : Prop :=
  (∃ d, q.stem = .plain (.group d)) ∧ q.next = .lung ∧ (Active q ∨ Middle q)

private theorem blockComplete (d : Dyut) : d ∈ block := by cases d <;> decide

-- coverage: 1.3.91 | exactAorist | Every member from dyut to kṛp gets both series in luṅ, with derived bases kept distinct.
-- reading: 1.3.91 | exactAorist | Kāśikā's inclusive dyutādi sequence using the Sanskrit Documents Dhātupāṭha bhvādi 1.842–866 with separately numbered variants | Root identity in the specified recension, lakāra, construction and proposed substitute | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactAorist : RuleExact "1.3.91" (both aorist) AoristOption := by
  constructor
  · intro q
    rw [both_iff, AoristOption]
    unfold aorist
    cases q.stem with
    | plain r => cases r <;> simp [blockComplete, and_assoc]
    | _ => simp
  · exact ⟨{stem := .plain (.group .luth), next := .lung, candidate := .ting 0}, by decide⟩
  · exact ⟨{stem := .plain (.group .dyut), next := .other, candidate := .ting 0}, by decide⟩

/-- Extract the subgroup by its starting point in the same lexical
sequence. The specification independently names its five entries. -/
def tailBlock := block.dropWhile fun r => decide (r ≠ .vrt)

def futureOrSan (q : Query) :=
  match q.stem with
  | .plain (.group d) => decide (d ∈ tailBlock) && decide (q.next ∈ [Next.sya,.san])
  | _ => false

def LastFive (d : Dyut) : Prop :=
  d = .vrt ∨ d = .vrdh ∨ d = .srdh ∨ d = .syand ∨ d = .krp

private theorem tail_iff (d : Dyut) : d ∈ tailBlock ↔ LastFive d := by
  have ht : tailBlock = [.vrt,.vrdh,.srdh,.syand,.krp] := by decide
  simp [ht, LastFive]

def FutureOrSan (q : Query) : Prop :=
  (∃ d, q.stem = .plain (.group d) ∧ LastFive d) ∧
  (q.next = .sya ∨ q.next = .san) ∧ (Active q ∨ Middle q)

-- coverage: 1.3.92 | exactFive | Precisely the five vṛt-group entries receive this two-series option before sya or san.
-- reading: 1.3.92 | exactFive | Kāśikā names vṛt, vṛdh, śṛdh, syand and kṛp, including both sya environments | Root identity, following suffix, construction and proposed substitute | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactFive : RuleExact "1.3.92" (both futureOrSan) FutureOrSan := by
  constructor
  · intro q
    rw [both_iff, FutureOrSan]
    unfold futureOrSan
    cases q.stem with
    | plain r => cases r <;> simp [tail_iff, and_assoc]
    | _ => simp
  · exact ⟨{stem := .plain (.group .srdh), next := .san, candidate := .ting 0}, by decide⟩
  · exact ⟨{stem := .plain (.group .srambh), next := .sya, candidate := .ting 0}, by decide⟩

def extendKrp (q : Query) :=
  decide (q.stem = .plain (.group .krp)) && (decide (q.next = .lut) || futureOrSan q)

def KrpOption (q : Query) : Prop :=
  q.stem = .plain (.group .krp) ∧
  (q.next = .lut ∨ q.next = .sya ∨ q.next = .san) ∧ (Active q ∨ Middle q)

-- coverage: 1.3.93 | exactExtension | Kḷp gains the luṭ alternative while retaining both sya and san options.
-- reading: 1.3.93 | exactExtension | Kāśikā takes ca to preserve 92 for the same kṛp root while adding luṭ | Kṛp of ability, following environment, construction and proposed series member | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactExtension : RuleExact "1.3.93" (both extendKrp) KrpOption := by
  constructor
  · intro q
    by_cases h : q.stem = .plain (.group .krp)
    · simp [both_iff, extendKrp, KrpOption, futureOrSan, h, tail_iff, LastFive]
    · simp [both_iff, extendKrp, KrpOption, h]
  · exact ⟨{stem := .plain (.group .krp), next := .lut, candidate := .ting 0}, by decide⟩
  · exact ⟨{stem := .plain (.group .vrt), next := .lut, candidate := .ting 0}, by decide⟩

/-- Only luṭ adds anything for kṛp. This concerns the difference
of the two local options, so luṅ remains outside both here. -/
theorem newOption (q : Query) :
    both extendKrp q = true ∧ both futureOrSan q = false ↔
    q.stem = .plain (.group .krp) ∧ q.next = .lut ∧ (Active q ∨ Middle q) := by
  rw [exactExtension.iff_spec, ← Bool.not_eq_true, exactFive.iff_spec, KrpOption, FutureOrSan]
  by_cases h : q.stem = .plain (.group .krp)
  · cases q.next <;> simp [h, LastFive] <;> exact fun ha hn => ha.resolve_left hn
  · simp [h]

end Panini.Certified.ActiveChoice
