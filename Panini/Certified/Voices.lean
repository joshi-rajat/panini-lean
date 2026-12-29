import Panini.RuleExact
import Panini.Batch.B016
import Panini.Batch.B018

/-!
# Independent grounds for selecting the middle series

Read the numbered sūtras with the Kāśikā on 1.3.12–14, 17 and each
passage below, before combining grants, restrictions and the residual
rule. The question is whether this particular sūtra supplies the
ātmanepada series in an agent construction. Another ground can give the
same series. In particular, a ñit root need not benefit the agent for
these grants to work. The statement that their *purpose* is to reach
the other cases does not turn lack of agent benefit into a condition.
Object, impersonal and karmakartṛ constructions belong to 1.3.13.

The current verbal base has already been identified. A derivative
containing a named root is distinct from the root itself. Transfer of
a grant to a desiderative, external prohibitions such as 1.3.79, and
additional vārttika grants are other operations. At 40 we include the
commentary's narrowing of udgamana to a luminary. No restriction to a
particular tense, person or number is made. We actually select a pada,
testing the proposed substitute for membership in that series, including
both āna substitutes. Formation and agreement determine which of its
members may be proposed in a particular derivation. We use B018's
affix classification. Its nine taṅ and two āna positions exhaust
the middle series. For this pada-only test any other parasmaipada
substitute of l can be represented by śatṛ, and a nonmember of both
series by any sup. The test makes no prediction about which individual
substitutes can be formed.

The lexical and semantic projections below distinguish every class the
chosen rules mention. They presuppose an analysis of this use, including
the syntactic scope of preverbs, the senses of homonyms and understood
arguments. They do not classify arbitrary strings.

Sources, including the augment convention at 1.3.17 and the two āna
members of 1.4.100 in the project's numbering
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/04/
-/

namespace Panini.Certified.Voices

open Batch
open B016 (Word)
open B018 (Affix Pada)

inductive Root where
  | stha | tap | yam | han | gam | rcch | prach | svar | rBhva | rJuhoty
  | sru | vidKnow | vidFind | hve | krDo | niLead | kram | jna | vad
  | grTud | grKry | car | daGive | other
  deriving DecidableEq, Repr

inductive Use where
  | agent | object | impersonal | objectAsAgent
  deriving DecidableEq, Repr

/-- The chain runs outwards from this base. Verbal augments are
transparent. A particle not construed as an upasarga (including a
karmapravacanīya), or the edge of this verbal unit, ends the search.
Words are morphological identities, with ut for ud and aang for āṅ. -/
inductive Left where
  | augment | preverb (w : Word) | particle (w : Word) | boundary
  deriving DecidableEq, Repr

inductive Role where
  | object | means | recipient | other
  deriving DecidableEq, Repr

inductive Kind where
  | sound | body | bodilyPart | other
  deriving DecidableEq, Repr

/-- Case form and kāraka are independent. The latter survives ellipsis.
The locus of a property is its bearer. -/
inductive Surface where
  | silent | third | fourth | other
  deriving DecidableEq, Repr

/-- The social setting of the transaction, not a choice of case.
See the Kāśikā and Nyāsa at 1.3.55 on aśiṣṭavyavahāra. -/
inductive Conduct where
  | ordinary | asista
  deriving DecidableEq, Repr

structure Argument where
  event : Nat := 0
  role : Role
  kind : Kind := .other
  locus : Option Nat := none
  form : Surface := .silent
  deriving DecidableEq, Repr

/-- Independent semantic descriptions. An event can have more than one.
The actor parameter in initiation and marriage is the person actually
becoming teacher or spouse. Glosses are explained at the rules. -/
inductive Meaning where
  | rivalry | hostileDisclosure | rebuke | service | daring
  | improveExisting | emphaticNarration | expend | prevail | avoidDefeat
  | honour | lift | initiate (teacher : Nat) | ascertain | payWages | settleDebt
  | freeCourse | enthusiasm | expansion | rise | stride | begin
  | deny | longingMemory | elucidate | soothe | understand | disagree
  | privateSolicitation | assent | marry (spouse : Nat) | other
  deriving DecidableEq, Repr

structure Query where
  root : Root
  use : Use := .agent
  left : List Left := []
  event : Nat := 0
  actor : Nat := 1
  conduct : Conduct := .ordinary
  luminaries : List Nat := []
  args : List Argument := []
  senses : List (Nat × Meaning) := []
  proposed : Affix := .ting 9
  deriving Repr

/-! ## Declarative description of the environment -/

def Middle (a : Affix) : Prop :=
  (∃ i : B018.Ting, a = .ting i ∧ 9 ≤ i.val) ∨ a = .shanac ∨ a = .kanac

def Grant (q : Query) : Prop := q.use = .agent ∧ Middle q.proposed

def Before (q : Query) (w : Word) : Prop :=
  ∃ n tail, q.left = List.replicate n .augment ++ .preverb w :: tail

/-- The genitive reading of sam in 54–55 is a modifier test. A
second preverb, e.g. pra, can intervene. -/
def Modifies (q : Query) (w : Word) : Prop :=
  ∃ near far, q.left = near ++ .preverb w :: far ∧
    ∀ t ∈ near, t = .augment ∨ ∃ u, t = .preverb u

def Linked (q : Query) (a : Argument) : Prop := a ∈ q.args ∧ a.event = q.event

def Transitive (q : Query) : Prop := ∃ a, Linked q a ∧ a.role = .object

def Means (q : Query) (s : Meaning) : Prop := (q.event, s) ∈ q.senses

/-! ## Execution on the complete chain, argument list and sense analysis -/

def chain : List Left → List Word
  | .augment :: xs => chain xs
  | .preverb p :: xs => p :: chain xs
  | _ => []

private theorem head_iff (xs : List Left) (w : Word) :
    (chain xs).head? = some w ↔
      ∃ n tail, xs = List.replicate n .augment ++ .preverb w :: tail := by
  constructor
  · induction xs with
    | nil => simp [chain]
    | cons x xs ih =>
      cases x with
      | augment =>
        intro h
        obtain ⟨n, tail, hx⟩ := ih h
        exact ⟨n+1, tail, by rw [List.replicate_succ, hx]; rfl⟩
      | preverb p =>
        intro h
        have he : p = w := Option.some.inj h
        exact ⟨0, xs, by rw [he]; rfl⟩
      | _ => simp [chain]
  · rintro ⟨n, tail, rfl⟩
    induction n with
    | zero => rfl
    | succ n ih => simpa [List.replicate_succ, chain] using ih

private theorem member_iff (xs : List Left) (w : Word) :
    w ∈ chain xs ↔ ∃ near far, xs = near ++ .preverb w :: far ∧
      ∀ t ∈ near, t = .augment ∨ ∃ u, t = .preverb u := by
  constructor
  · induction xs with
    | nil => simp [chain]
    | cons x xs ih =>
      intro h
      cases x with
      | augment =>
        obtain ⟨near, far, e, hf⟩ := ih h
        refine ⟨.augment :: near, far, by rw [e]; rfl, ?_⟩
        intro t ht
        rcases List.mem_cons.mp ht with rfl | h'
        · exact Or.inl rfl
        · exact hf t h'
      | preverb p =>
        rcases List.mem_cons.mp h with rfl | h'
        · exact ⟨[], xs, rfl, by simp⟩
        obtain ⟨near, far, e, hf⟩ := ih h'
        refine ⟨.preverb p :: near, far, by rw [e]; rfl, ?_⟩
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact Or.inr ⟨p, rfl⟩
        · exact hf t ht'
      | _ => simp [chain] at h
  · rintro ⟨near, far, rfl, hf⟩
    induction near with
    | nil => simp [chain]
    | cons t ts ih =>
      have rec := ih (fun p hp => hf p (List.mem_cons_of_mem _ hp))
      rcases hf t List.mem_cons_self with rfl | ⟨u, rfl⟩
      · exact rec
      · exact List.mem_cons_of_mem _ rec

inductive Position where
  | unrestricted | nextTo (ws : List Word) | attached (w : Word) | bare | prefixed

def acceptsPosition (p : Position) (xs : List Word) : Bool :=
  match p with
  | .unrestricted => true
  | .nextTo ws => ws.any fun w => decide (xs.head? = some w)
  | .attached w => decide (w ∈ xs)
  | .bare => xs.isEmpty
  | .prefixed => !xs.isEmpty

def Position.spec (p : Position) (q : Query) : Prop :=
  match p with
  | .unrestricted => True
  | .nextTo ws => ∃ w ∈ ws, Before q w
  | .attached w => Modifies q w
  | .bare => ¬ ∃ w, Before q w
  | .prefixed => ∃ w, Before q w

private theorem position_iff (p : Position) (q : Query) :
    acceptsPosition p (chain q.left) = true ↔ p.spec q := by
  have someHead : (∃ w, Before q w) ↔ chain q.left ≠ [] := by
    unfold Before
    simp only [← head_iff]
    cases chain q.left <;> simp
  cases p with
  | unrestricted => simp [acceptsPosition, Position.spec]
  | nextTo ws => simp [acceptsPosition, Position.spec, Before, List.any_eq_true, head_iff]
  | attached w => simp [acceptsPosition, Position.spec, Modifies, member_iff]
  | bare | prefixed => simp [acceptsPosition, Position.spec, someHead]


inductive Condition where
  | plain | transitive | intransitive | soundObject | internalObject
  | third | thirdRecipient | transitiveWithoutLonging | celestialRise
  | meanings (senses : Nat → List Meaning)

/-- The first filtering step extracts only dependents of this event.
Objects are collected independently of case morphology and realization. -/
def evaluate (c : Condition) (q : Query) : Bool :=
  let linked := q.args.filter (fun a => decide (a.event = q.event))
  let objects := linked.filter (fun a => decide (a.role = .object))
  let thirds := linked.filter (fun a => decide (a.form = .third))
  match c with
  | .plain => true
  | .celestialRise => decide (q.actor ∈ q.luminaries) &&
      decide ((q.event, Meaning.rise) ∈ q.senses)
  | .transitive => !objects.isEmpty
  | .transitiveWithoutLonging => !objects.isEmpty &&
      !(q.senses.any fun e => decide (e = (q.event, .longingMemory)))
  | .intransitive => objects.isEmpty
  | .soundObject => objects.any (fun a => decide (a.kind = .sound))
  | .internalObject => objects.any (fun a =>
      decide (a.locus = some q.actor) && !decide (a.kind ∈ [Kind.body, .bodilyPart]))
  | .third => !thirds.isEmpty
  | .thirdRecipient => decide (q.conduct = .asista) &&
      thirds.any (fun a => decide (a.role = .recipient))
  | .meanings ss => q.senses.any fun e =>
      decide (e.1 = q.event) && decide (e.2 ∈ ss q.actor)

def Condition.spec (c : Condition) (q : Query) : Prop :=
  match c with
  | .plain => True
  | .celestialRise => q.actor ∈ q.luminaries ∧ Means q .rise
  | .transitive => Transitive q
  | .transitiveWithoutLonging => Transitive q ∧ ¬ Means q .longingMemory
  | .intransitive => ¬ Transitive q
  | .soundObject => ∃ a, Linked q a ∧ a.role = .object ∧ a.kind = .sound
  | .internalObject => ∃ a, Linked q a ∧ a.role = .object ∧ a.locus = some q.actor ∧
      a.kind ≠ .body ∧ a.kind ≠ .bodilyPart
  | .third => ∃ a, Linked q a ∧ a.form = .third
  | .thirdRecipient => q.conduct = .asista ∧
      ∃ a, Linked q a ∧ a.form = .third ∧ a.role = .recipient
  | .meanings ss => ∃ s ∈ ss q.actor, Means q s

private theorem nonempty_iff {α : Type} (l : List α) :
    (!l.isEmpty) = true ↔ ∃ a, a ∈ l := by cases l <;> simp

private theorem evaluation (c : Condition) (q : Query) :
    evaluate c q = true ↔ c.spec q := by
  cases c with
  | meanings ss =>
    simp only [evaluate, Condition.spec, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Means]
    constructor
    · rintro ⟨⟨e, s⟩, hm, he, hs⟩
      exact ⟨s, hs, by change e = q.event at he; rw [← he]; exact hm⟩
    · rintro ⟨s, hs, hm⟩
      exact ⟨(q.event, s), hm, rfl, hs⟩
  | transitiveWithoutLonging =>
    have hm : (q.senses.any fun e => decide (e = (q.event, .longingMemory))) = true ↔
        Means q .longingMemory := by
      rw [List.any_eq_true]
      simp only [Means, decide_eq_true_eq, exists_eq_right]
    have hn (x : Bool) : (!x) = true ↔ ¬ x = true := by cases x <;> decide
    simp only [evaluate, Condition.spec, Transitive, Bool.and_eq_true,
      List.mem_filter, decide_eq_true_eq, Linked, hn, hm]
    have h := nonempty_iff ((q.args.filter (fun a => decide (a.event = q.event))).filter
      (fun a => decide (a.role = .object)))
    simp only [List.mem_filter, decide_eq_true_eq, hn] at h
    rw [h]
  | transitive | third =>
    simp only [evaluate, Condition.spec, Transitive, nonempty_iff, List.mem_filter,
      decide_eq_true_eq, Linked]
  | intransitive =>
    have h := nonempty_iff ((q.args.filter (fun a => decide (a.event = q.event))).filter
      (fun a => decide (a.role = .object)))
    simp only [List.mem_filter, decide_eq_true_eq] at h
    unfold evaluate Condition.spec
    simp only [Transitive, Linked, ← h]
    simp
  | _ =>
    simp [evaluate, Condition.spec, List.any_eq_true, Linked, Means, and_assoc,
      and_comm, and_left_comm, not_or]

structure Instruction where
  roots : List Root
  position : Position
  condition : Condition

def select (i : Instruction) (q : Query) : Option Pada :=
  if decide (q.use = .agent) && decide (q.root ∈ i.roots) &&
    acceptsPosition i.position (chain q.left) && evaluate i.condition q
  then some .atmane else none

def run (i : Instruction) (q : Query) : Bool :=
  match select i q with
  | none => false
  | some p => decide (B018.padaOf q.proposed = some p)

private theorem middle_iff (a : Affix) : B018.padaOf a = some .atmane ↔ Middle a := by
  cases a with
  | ting i =>
    simp [Middle, B018.padaOf, B018.padaAt]
  | _ => simp [Middle, B018.padaOf]

private theorem run_iff (i : Instruction) (q : Query) :
    run i q = true ↔ Grant q ∧ q.root ∈ i.roots ∧
      i.position.spec q ∧ i.condition.spec q := by
  by_cases active : (decide (q.use = .agent) && decide (q.root ∈ i.roots) &&
      acceptsPosition i.position (chain q.left) && evaluate i.condition q) = true
  · have h := active
    simp only [Bool.and_eq_true, decide_eq_true_eq, position_iff, evaluation] at h
    have hs : select i q = some .atmane := if_pos active
    simp [run, hs, Grant, middle_iff, h.1.1.1, h.1.1.2, h.1.2, h.2]
  · have hs : select i q = none := if_neg active
    simp only [Bool.and_eq_true, decide_eq_true_eq, position_iff, evaluation] at active
    refine iff_of_false (by simp [run, hs]) ?_
    rintro ⟨⟨ha, _⟩, hr, hp, hc⟩
    exact active ⟨⟨⟨ha, hr⟩, hp⟩, hc⟩


/-! ## The inherited intransitive constraint

For 27 and 28 the separate proposal to extend the result to one's own
body part is expressly a vārttika. For 29 we likewise distinguish the
addition of dṛś from the actual seven designations in the sūtra. Read
ṛcch as the independent root, not a replacement of ṛ. Both bhvādi and
juhotyādi ṛ are included. Vid here is the knowledge entry only. -/

def standing : Instruction := ⟨[.stha], .nextTo [.upa], .intransitive⟩

def Upastha (q : Query) : Prop :=
  Grant q ∧ q.root = .stha ∧ Before q .upa ∧ ¬ Transitive q

-- coverage: 1.3.26 | exactStanding | Upa before sthā with no object of the event selects the middle series.
-- reading: 1.3.26 | exactStanding | Kāśikā carries upa and sthā without the mantra condition | Parsed root, preverb chain and complete kārakas, including implicit objects | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactStanding : RuleExact "1.3.26" (run standing) Upastha := by
  constructor
  · intro q
    simp [run_iff, standing, Upastha, Position.spec, Condition.spec]
  · exact ⟨{root := .stha, left := [.augment, .preverb .upa]}, by decide⟩
  · exact ⟨{root := .stha, left := [.preverb .upa], args := [{role := .object}]}, by decide⟩

def heat : Instruction := ⟨[.tap], .nextTo [.ut, .vi], .intransitive⟩

def Tap (q : Query) : Prop :=
  Grant q ∧ q.root = .tap ∧ (Before q .ut ∨ Before q .vi) ∧ ¬ Transitive q

-- coverage: 1.3.27 | exactHeat | Intransitive tap with ud or vi selects the middle series.
-- reading: 1.3.27 | exactHeat | Kāśikā sūtra reading carrying akarmaka, apart from the own-limb vārttika | Parsed tapati, upasargas, semantic objects | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactHeat : RuleExact "1.3.27" (run heat) Tap := by
  constructor
  · intro q
    simp [run_iff, heat, Tap, Position.spec, Condition.spec, or_and_right, exists_or]
  · exact ⟨{root := .tap, left := [.preverb .ut]}, by decide⟩
  · exact ⟨{root := .tap, left := [.preverb .vi], args := [{role := .object}]}, by decide⟩


def drawStrike : Instruction := ⟨[.yam, .han], .nextTo [.aang], .intransitive⟩

def AngPair (q : Query) : Prop :=
  Grant q ∧ (q.root = .yam ∨ q.root = .han) ∧ Before q .aang ∧ ¬ Transitive q

-- coverage: 1.3.28 | exactPair | Āṅ before yam or han supplies the middle on the intransitive reading only.
-- reading: 1.3.28 | exactPair | Kāśikā on yam uparame and han hiṃsāgatyoḥ, with inherited akarmaka, separate from the own-limb supplement | Lexical entries, verbal chain and valency | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactPair : RuleExact "1.3.28" (run drawStrike) AngPair := by
  constructor
  · intro q
    simp [run_iff, drawStrike, AngPair, Position.spec, Condition.spec]
  · exact ⟨{root := .han, left := [.preverb .aang], proposed := .ting 10}, by decide⟩
  · exact ⟨{root := .yam, left := [.preverb .aang], args := [{role := .object}]}, by decide⟩

def samGroup : Instruction :=
  ⟨[.gam, .rcch, .prach, .svar, .rBhva, .rJuhoty, .sru, .vidKnow], .nextTo [.sam],
    .intransitive⟩

def SamIntransitive (q : Query) : Prop :=
  Grant q ∧
    (q.root = .gam ∨ q.root = .rcch ∨ q.root = .prach ∨ q.root = .svar ∨
      q.root = .rBhva ∨ q.root = .rJuhoty ∨ q.root = .sru ∨ q.root = .vidKnow) ∧
    Before q .sam ∧ ¬ Transitive q

-- coverage: 1.3.29 | exactSamGroup | The complete sam group takes the middle in the absence of a semantic object.
-- reading: 1.3.29 | exactSamGroup | Kāśikā includes both ṛ entries, lexical ṛcch and knowledge vid, with dṛś a separate addition | Disambiguated roots, semantic arguments and parsed sam | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactSamGroup : RuleExact "1.3.29" (run samGroup) SamIntransitive := by
  constructor
  · intro q
    simp [run_iff, samGroup, SamIntransitive, Position.spec, Condition.spec]
  · exact ⟨{root := .rJuhoty, left := [.preverb .sam]}, by decide⟩
  · exact ⟨{root := .vidFind, left := [.preverb .sam]}, by decide⟩

/-! ## The end of the intransitivity condition

A rival call in 31 means calling someone with the intention to surpass
that person. The verbal action is still a call. A separate proposal for
as and ūh in the commentary on 30 does not belong to the hve rule. -/

def calls : Instruction := ⟨[.hve], .nextTo [.ni, .sam, .upa, .vi], .plain⟩

def Calling (q : Query) : Prop :=
  Grant q ∧ q.root = .hve ∧
    (Before q .ni ∨ Before q .sam ∨ Before q .upa ∨ Before q .vi)

-- coverage: 1.3.30 | exactCalls | Ni, sam, upa or vi before hve selects the middle regardless of valency.
-- reading: 1.3.30 | exactCalls | Kāśikā ends the intransitive restriction here, with no requirement about the agent receiving the result | Calling root hveñ, analyzed left context | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactCalls : RuleExact "1.3.30" (run calls) Calling := by
  constructor
  · intro q
    simp [run_iff, calls, Calling, Position.spec, Condition.spec, or_and_right, exists_or]
  · exact ⟨{root := .hve, left := [.preverb .upa], args := [{role := .object}]}, by decide⟩
  · exact ⟨{root := .hve, left := [.particle .ni]}, by decide⟩

def challenge : Instruction := ⟨[.hve], .nextTo [.aang], .meanings fun _ => [.rivalry]⟩

def RivalCall (q : Query) : Prop :=
  Grant q ∧ q.root = .hve ∧ Before q .aang ∧ Means q .rivalry

-- coverage: 1.3.31 | exactChallenge | The āṅ plus hve call must be a challenge to select the middle on this ground.
-- reading: 1.3.31 | exactChallenge | Kāśikā reads spardhā as the competitive purpose of calling | Preverb status, root and intentions indexed by event | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactChallenge : RuleExact "1.3.31" (run challenge) RivalCall := by
  constructor
  · intro q
    simp [run_iff, challenge, RivalCall, Position.spec, Condition.spec]
  · exact ⟨{root := .hve, left := [.preverb .aang], senses := [(0, .rivalry)]}, by decide⟩
  · exact ⟨{root := .hve, left := [.preverb .aang], senses := [(1, .rivalry)]}, by decide⟩

/-! ## Kṛñ and ṇīñ

Kāśikā 32 takes gandhana as hostile disclosure, avakṣepaṇa as rebuke,
sevana as attendance, sāhasikya as a rash undertaking, pratiyatna as
adding a quality to something already present, prakathana as emphatic
narration, and upayoga as allocating resources for a purpose. The
prefixes in its examples are not extra lexical conditions. For 33 both
overpowering and remaining undefeated count as prasahana. In 34 sound
must itself be the object, as opposed to an instrument or the mere
occurrence of noise during the action. -/

def doing : Instruction := ⟨[.krDo], .unrestricted, .meanings fun _ =>
  [.hostileDisclosure, .rebuke, .service, .daring, .improveExisting, .emphaticNarration,
   .expend]⟩

def SpecialDoing (q : Query) : Prop :=
  Grant q ∧ q.root = .krDo ∧
    (Means q .hostileDisclosure ∨ Means q .rebuke ∨ Means q .service ∨
     Means q .daring ∨ Means q .improveExisting ∨ Means q .emphaticNarration ∨ Means q .expend)

-- coverage: 1.3.32 | exactDoing | Seven uses of kṛñ independently select the middle at this stage.
-- reading: 1.3.32 | exactDoing | Kāśikā on gandhana through upayoga, prior to any separate prohibition under 1.3.79 | Kṛñ identity and semantic analyses of events | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactDoing : RuleExact "1.3.32" (run doing) SpecialDoing := by
  constructor
  · intro q
    simp [run_iff, doing, SpecialDoing, Position.spec, Condition.spec, or_and_right, exists_or]
  · exact ⟨{root := .krDo, left := [.preverb .upa], senses := [(0, .improveExisting)]}, by decide⟩
  · exact ⟨{root := .krDo, senses := [(0, .other), (4, .service)]}, by decide⟩

def victory : Instruction :=
  ⟨[.krDo], .nextTo [.adhi], .meanings fun _ => [.prevail, .avoidDefeat]⟩

def Prevailing (q : Query) : Prop :=
  Grant q ∧ q.root = .krDo ∧ Before q .adhi ∧
    (Means q .prevail ∨ Means q .avoidDefeat)

-- coverage: 1.3.33 | exactVictory | Adhi plus kṛñ in either sense of prasahana selects the middle series.
-- reading: 1.3.33 | exactVictory | Kāśikā admits abhibhava and aparājaya, distinguishing the preverb from those illustrated at 32 | Lexical identity, preverb structure and event senses | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactVictory : RuleExact "1.3.33" (run victory) Prevailing := by
  constructor
  · intro q
    simp [run_iff, victory, Prevailing, Position.spec, Condition.spec, or_and_right, exists_or]
  · exact ⟨{root := .krDo, left := [.preverb .adhi], senses := [(0, .avoidDefeat)]}, by decide⟩
  · exact ⟨{root := .krDo, left := [.preverb .adhi], senses := [(0, .other)]}, by decide⟩

def voiceChange : Instruction := ⟨[.krDo], .nextTo [.vi], .soundObject⟩

def SoundAsObject (q : Query) : Prop :=
  Grant q ∧ q.root = .krDo ∧ Before q .vi ∧
    ∃ a, Linked q a ∧ a.role = .object ∧ a.kind = .sound

-- coverage: 1.3.34 | exactSound | Middle selection for vi plus kṛñ requires sound as a linked karman.
-- reading: 1.3.34 | exactSound | Kāśikā takes karman as the kāraka, not the activity | Root and preverb, event identities, referents and semantic roles | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactSound : RuleExact "1.3.34" (run voiceChange) SoundAsObject := by
  constructor
  · intro q
    simp [run_iff, voiceChange, SoundAsObject, Position.spec, Condition.spec]
  · exact ⟨{root := .krDo, left := [.preverb .vi],
            args := [{role := .object, kind := .sound}]}, by decide⟩
  · exact ⟨{root := .krDo, left := [.preverb .vi],
            args := [{role := .means, kind := .sound}, {role := .object}]}, by decide⟩

def noObject : Instruction := ⟨[.krDo], .nextTo [.vi], .intransitive⟩

def ObjectlessDoing (q : Query) : Prop :=
  Grant q ∧ q.root = .krDo ∧ Before q .vi ∧ ¬ Transitive q

-- coverage: 1.3.35 | exactNoObject | Intransitive vi plus kṛñ gives an independent middle grant.
-- reading: 1.3.35 | exactNoObject | Kāśikā carries vi and kṛñ but replaces the sound-object condition by intransitivity | Complete kārakas of each event and identified upasarga | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactNoObject : RuleExact "1.3.35" (run noObject) ObjectlessDoing := by
  constructor
  · intro q
    simp [run_iff, noObject, ObjectlessDoing, Position.spec, Condition.spec]
  · exact ⟨{root := .krDo, left := [.preverb .vi], args := [{event := 1, role := .object}]}, by decide⟩
  · exact ⟨{root := .krDo, left := [.preverb .vi], args := [{role := .object}]}, by decide⟩

/-- No amount of unrelated context allows both grounds of vi-kṛ at once. -/
theorem distinctVikr (q : Query) (h : run voiceChange q = true) :
    run noObject q = false := by
  obtain ⟨_, _, _, a, ha, hr, _⟩ := exactSound.iff_spec q |>.mp h
  cases he : run noObject q with
  | false => rfl
  | true => exact False.elim (((exactNoObject.iff_spec q).mp he).2.2.2 ⟨a, ha, hr⟩)


/-! At 36, nī covers showing honour, raising, initiating a pupil so as
to become the teacher oneself, establishing a proposition, payment of
wages, discharging a debt or similar obligation, and allocation of
resources. For 37 we read *aśarīre* with the pinned sūtra and the
Kāśikā's exposition. The expanded ss field in the data has the opposite
polarity. Both whole bodies and their parts are excluded here.
Locus is independent of semantic role and includes
any nonbodily state located in the agent. -/

def leading : Instruction := ⟨[.niLead], .unrestricted, .meanings fun agent =>
  [.honour, .lift, .initiate agent, .ascertain, .payWages, .settleDebt, .expend]⟩

def SpecialLeading (q : Query) : Prop :=
  Grant q ∧ q.root = .niLead ∧
    (Means q .honour ∨ Means q .lift ∨ Means q (.initiate q.actor) ∨
     Means q .ascertain ∨ Means q .payWages ∨ Means q .settleDebt ∨ Means q .expend)

-- coverage: 1.3.36 | exactLeading | Seven senses of ṇīñ select the middle series, with agent identity checked on initiation.
-- reading: 1.3.36 | exactLeading | Kāśikā from sammānana through vyaya, interpreting ācāryakaraṇa as becoming the pupil's teacher oneself | Root, agent identity and semantic descriptions of the events | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactLeading : RuleExact "1.3.36" (run leading) SpecialLeading := by
  constructor
  · intro q
    simp [run_iff, leading, SpecialLeading, Position.spec, Condition.spec, or_and_right, exists_or]
  · exact ⟨{root := .niLead, left := [.preverb .upa], senses := [(0, .initiate 1)]}, by decide⟩
  · exact ⟨{root := .niLead, left := [.preverb .upa], senses := [(0, .initiate 2)]}, by decide⟩

def internal : Instruction := ⟨[.niLead], .unrestricted, .internalObject⟩

def InAgent (q : Query) : Prop :=
  Grant q ∧ q.root = .niLead ∧
    ∃ a, Linked q a ∧ a.role = .object ∧ a.locus = some q.actor ∧
      a.kind ≠ .body ∧ a.kind ≠ .bodilyPart

-- coverage: 1.3.37 | exactInternal | Nī with a nonbodily object located in the agent selects the middle.
-- reading: 1.3.37 | exactInternal | Kāśikā on aśarīre excludes both body and body part and requires a true karman | Semantic roles, bearer relation, bodily status and agent identity | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactInternal : RuleExact "1.3.37" (run internal) InAgent := by
  constructor
  · intro q
    simp [run_iff, internal, InAgent, Position.spec, Condition.spec]
  · exact ⟨{root := .niLead, left := [.preverb .vi],
            args := [{role := .object, locus := some 1}]}, by decide⟩
  · exact ⟨{root := .niLead, left := [.preverb .vi],
            args := [{role := .object, locus := some 1, kind := .bodilyPart}]}, by decide⟩

/-! ## Jñā and vad

Kāśikā says the denial reading occurs with a preverb. Apa illustrates
the construction without restricting 44 to that preverb. Instruments
expressed by a genitive with jñā remain instruments when checking 45.
In 46 we model the *additional* ground, explicitly called sakarmakārtha
in the commentary. The intransitive grant of 45 remains separate. -/

def deny : Instruction := ⟨[.jna], .prefixed, .meanings fun _ => [.deny]⟩

def Disavowal (q : Query) : Prop :=
  Grant q ∧ q.root = .jna ∧ (∃ w, Before q w) ∧ Means q .deny

-- coverage: 1.3.44 | exactDenial | Prefixed jñā in denial supplies the middle series.
-- reading: 1.3.44 | exactDenial | Kāśikā takes apahnava as disavowal and excludes the bare root in this reading | Identified jānāti, preverb status and event meaning | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactDenial : RuleExact "1.3.44" (run deny) Disavowal := by
  constructor
  · intro q
    simp [run_iff, deny, Disavowal, Position.spec, Condition.spec]
  · exact ⟨{root := .jna, left := [.preverb .apa], senses := [(0, .deny)]}, by decide⟩
  · exact ⟨{root := .jna, left := [.particle .apa], senses := [(0, .deny)]}, by decide⟩

def know : Instruction := ⟨[.jna], .unrestricted, .intransitive⟩

def IntransitiveJna (q : Query) : Prop :=
  Grant q ∧ q.root = .jna ∧ ¬ Transitive q

-- coverage: 1.3.45 | exactKnow | Lack of a semantic object suffices for the middle grant of jñā.
-- reading: 1.3.45 | exactKnow | Kāśikā distinguishes an instrument in a knowledge-based activity from an object known | All semantic roles including unspoken objects | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactKnow : RuleExact "1.3.45" (run know) IntransitiveJna := by
  constructor
  · intro q
    simp [run_iff, know, IntransitiveJna, Position.spec, Condition.spec]
  · exact ⟨{root := .jna, args := [{role := .means, form := .other}]}, by decide⟩
  · exact ⟨{root := .jna, args := [{role := .means}, {role := .object}]}, by decide⟩


def recognize : Instruction :=
  ⟨[.jna], .nextTo [.sam, .prati], .transitiveWithoutLonging⟩

def TransitiveJna (q : Query) : Prop :=
  Grant q ∧ q.root = .jna ∧ (Before q .sam ∨ Before q .prati) ∧
    Transitive q ∧ ¬ Means q .longingMemory

-- coverage: 1.3.46 | exactRecognition | In transitive jñā the sam or prati grant excludes recollection with longing.
-- reading: 1.3.46 | exactRecognition | Kāśikā's sakarmakārtha reading with ādhyāna as utkaṇṭhāsmaraṇa | Linked preverb, complete kārakas and event meanings | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactRecognition : RuleExact "1.3.46" (run recognize) TransitiveJna := by
  constructor
  · intro q
    simp [run_iff, recognize, TransitiveJna, Position.spec, Condition.spec,
      or_and_right, exists_or]
  · exact ⟨{root := .jna, left := [.preverb .prati], args := [{role := .object}]}, by decide⟩
  · exact ⟨{root := .jna, left := [.preverb .sam], args := [{role := .object}],
            senses := [(0, .longingMemory)]}, by decide⟩

/-- On the two prefixed uses, removing the longing interpretation
guarantees coverage by one of the two local grounds at either valency. -/
theorem bothValencies (q : Query) (h : Before q .sam ∨ Before q .prati)
    (hs : ¬ Means q .longingMemory) :
    run know q = true ∨ run recognize q = true ↔ Grant q ∧ q.root = .jna := by
  rw [exactKnow.iff_spec, exactRecognition.iff_spec]
  by_cases ht : Transitive q <;> simp [IntransitiveJna, TransitiveJna, ht, h, hs]

/-- Bhāsana is making things clear, upasaṃbhāṣā is soothing, jñāna is
correct understanding, yatna is displaying zeal, vimati is divergence
of views, and upamantraṇa is private solicitation. The distinct human
speaker condition of 48 is absent here. -/
def speech : Instruction := ⟨[.vad], .unrestricted, .meanings fun _ =>
  [.elucidate, .soothe, .understand, .enthusiasm, .disagree, .privateSolicitation]⟩

def SpecialSpeech (q : Query) : Prop :=
  Grant q ∧ q.root = .vad ∧ (Means q .elucidate ∨ Means q .soothe ∨
    Means q .understand ∨ Means q .enthusiasm ∨ Means q .disagree ∨ Means q .privateSolicitation)

-- coverage: 1.3.47 | exactSpeech | The six specified uses of vad independently give the middle series.
-- reading: 1.3.47 | exactSpeech | Kāśikā from bhāsana through upamantraṇa, before the joint utterance rules | Vad identity and contextual event meanings | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactSpeech : RuleExact "1.3.47" (run speech) SpecialSpeech := by
  constructor
  · intro q
    simp [run_iff, speech, SpecialSpeech, Position.spec, Condition.spec, or_and_right, exists_or]
  · exact ⟨{root := .vad, left := [.preverb .upa], senses := [(0, .soothe)]}, by decide⟩
  · exact ⟨{root := .vad, left := [.preverb .upa], senses := [(0, .other)]}, by decide⟩

/-! ## Gṝ, car, dāṇ and yam

Gṝ in 51 and 52 denotes the tudādi entry, distinct from the homophone
in kryādi. Its use with sam in 52 expresses assent or undertaking to
do something. Neither rule requires that the event be one of swallowing. -/

def avaGr : Instruction := ⟨[.grTud], .nextTo [.ava], .plain⟩

def AvaGiranam (q : Query) : Prop := Grant q ∧ q.root = .grTud ∧ Before q .ava

-- coverage: 1.3.51 | exactAva | Ava before the tudādi root gṝ gives the middle series.
-- reading: 1.3.51 | exactAva | Kāśikā identifies the root by nigaraṇa and excludes the kryādi sound root | Disambiguated lexical entry, verbal chain | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactAva : RuleExact "1.3.51" (run avaGr) AvaGiranam := by
  constructor
  · intro q
    simp [run_iff, avaGr, AvaGiranam, Position.spec, Condition.spec]
  · exact ⟨{root := .grTud, left := [.preverb .ava], proposed := .ting 11}, by decide⟩
  · exact ⟨{root := .grKry, left := [.preverb .ava]}, by decide⟩

def samGr : Instruction := ⟨[.grTud], .nextTo [.sam], .meanings fun _ => [.assent]⟩

def Agreement (q : Query) : Prop :=
  Grant q ∧ q.root = .grTud ∧ Before q .sam ∧ Means q .assent

-- coverage: 1.3.52 | exactAgreement | Sam with the same gṝ root supplies the middle specifically in assent or undertaking.
-- reading: 1.3.52 | exactAgreement | Kāśikā takes pratijñāna as abhyupagama and carries the tudādi entry | Homonym analysis, preverb and event sense | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactAgreement : RuleExact "1.3.52" (run samGr) Agreement := by
  constructor
  · intro q
    simp [run_iff, samGr, Agreement, Position.spec, Condition.spec]
  · exact ⟨{root := .grTud, left := [.preverb .sam], senses := [(0, .assent)]}, by decide⟩
  · exact ⟨{root := .grTud, left := [.preverb .sam], senses := [(0, .other)]}, by decide⟩

def udCar : Instruction := ⟨[.car], .nextTo [.ut], .transitive⟩

def TransitiveCar (q : Query) : Prop :=
  Grant q ∧ q.root = .car ∧ Before q .ut ∧ Transitive q

-- coverage: 1.3.53 | exactUdCar | Ud before car gives the middle on a transitive reading.
-- reading: 1.3.53 | exactUdCar | Kāśikā requires a semantic karman, irrespective of audible case morphology | Verbal chain and complete argument structure | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactUdCar : RuleExact "1.3.53" (run udCar) TransitiveCar := by
  constructor
  · intro q
    simp [run_iff, udCar, TransitiveCar, Position.spec, Condition.spec]
  · exact ⟨{root := .car, left := [.preverb .ut], args := [{role := .object}]}, by decide⟩
  · exact ⟨{root := .car, left := [.preverb .ut], args := [{event := 1, role := .object}]}, by decide⟩

/-! For sam, take the genitive modifier reading in the commentary
on 55. The instrumental case itself must be heard and linked to this
event in 54. For 55 the same nominal bears that case and contributes
the dative recipient meaning. The exceptional social context of this
usage is explicit. The role identifies the intended recipient even
where the referent is construed as an instrument for case marking.
See also the Nyāsa and Bālamanoramā at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.55.htm
-/

def samCar : Instruction := ⟨[.car], .attached .sam, .third⟩

def WithThird (q : Query) : Prop :=
  Grant q ∧ q.root = .car ∧ Modifies q .sam ∧ ∃ a, Linked q a ∧ a.form = .third

-- coverage: 1.3.54 | exactSamCar | Sam modifying car and an overt third case linked to that event license the middle.
-- reading: 1.3.54 | exactSamCar | Kāśikā 54–55 requires audible tṛtīyā and takes sam as a modifier across intervening preverbs | Preverb scope, event links and expressed cases | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactSamCar : RuleExact "1.3.54" (run samCar) WithThird := by
  constructor
  · intro q
    simp [run_iff, samCar, WithThird, Position.spec, Condition.spec]
  · exact ⟨{root := .car, left := [.preverb .sam],
            args := [{role := .means, form := .third}]}, by decide⟩
  · exact ⟨{root := .car, left := [.preverb .sam], args := [{role := .means}]}, by decide⟩

def give : Instruction := ⟨[.daGive], .attached .sam, .thirdRecipient⟩

def RecipientThird (q : Query) : Prop :=
  Grant q ∧ q.root = .daGive ∧ Modifies q .sam ∧ q.conduct = .asista ∧
    ∃ a, Linked q a ∧ a.form = .third ∧ a.role = .recipient

-- coverage: 1.3.55 | exactGiving | For sam modifying dāṇ, the expressed instrumental must itself denote the recipient in aśiṣṭa usage.
-- reading: 1.3.55 | exactGiving | Kāśikā and Nyāsa on the exceptional third case for a fourth-case meaning and on sam separated by pra | Dāṇ dāne, analyzed transaction setting, intended roles, surface cases and modifier chain | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.55.htm
theorem exactGiving : RuleExact "1.3.55" (run give) RecipientThird := by
  constructor
  · intro q
    simp [run_iff, give, RecipientThird, Position.spec, Condition.spec]
  · exact ⟨{root := .daGive, left := [.preverb .pra, .preverb .sam], conduct := .asista,
            args := [{role := .recipient, form := .third}]}, by decide⟩
  · exact ⟨{root := .daGive, left := [.preverb .pra, .preverb .sam], conduct := .asista,
            args := [{role := .recipient, form := .fourth}, {role := .means, form := .third}]},
      by decide⟩

def wed : Instruction :=
  ⟨[.yam], .nextTo [.upa], .meanings fun agent => [.marry agent]⟩

def TakingInMarriage (q : Query) : Prop :=
  Grant q ∧ q.root = .yam ∧ Before q .upa ∧ Means q (.marry q.actor)

-- coverage: 1.3.56 | exactMarriage | Upa plus yam selects the middle when the agent takes a spouse in marriage.
-- reading: 1.3.56 | exactMarriage | Kāśikā limits svakaraṇa to pāṇigrahaṇa by the actor, excluding other acquisitions and providing a wife for another | Preverb, marriage event and identity of the marrying party | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactMarriage : RuleExact "1.3.56" (run wed) TakingInMarriage := by
  constructor
  · intro q
    simp [run_iff, wed, TakingInMarriage, Position.spec, Condition.spec]
  · exact ⟨{root := .yam, left := [.preverb .upa], senses := [(0, .marry 1)]}, by decide⟩
  · exact ⟨{root := .yam, left := [.preverb .upa], senses := [(0, .marry 2)]}, by decide⟩


/-! ## Kram and its interaction with an optional rule

Here the input to a restriction is obtained by running the earlier
rule. Thus 38 gives the initial semantic test. Rule 39 limits the
prefixed part of its result, preserving unprefixed kram. It cannot
independently grant the middle for an arbitrary action described by
upa-kram or parā-kram. The three subsequent grounds work separately.
Finally 43 is aprāptavibhāṣā. It introduces alternatives for bare kram
outside the three already mandatory senses.
-/

def movements : Instruction :=
  ⟨[.kram], .unrestricted, .meanings fun _ => [.freeCourse, .enthusiasm, .expansion]⟩

def ThreeSenses (q : Query) : Prop :=
  Means q .freeCourse ∨ Means q .enthusiasm ∨ Means q .expansion

def Movement (q : Query) : Prop := Grant q ∧ q.root = .kram ∧ ThreeSenses q

-- coverage: 1.3.38 | exactMovement | Kram receives the middle on the three specified readings before the preverb restriction.
-- reading: 1.3.38 | exactMovement | Kāśikā on vṛtti, sarga and tāyana as unimpeded course, zeal and expansion, prior to 39 | Lexical entry and event meanings | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactMovement : RuleExact "1.3.38" (run movements) Movement := by
  constructor
  · intro q
    simp [run_iff, movements, Movement, ThreeSenses, Position.spec, Condition.spec,
      or_and_right, exists_or]
  · exact ⟨{root := .kram, senses := [(0, .freeCourse)]}, by decide⟩
  · exact ⟨{root := .kram, senses := [(0, .begin)]}, by decide⟩

def retain (q : Query) : Bool :=
  run movements q && (acceptsPosition .bare (chain q.left) ||
    acceptsPosition (.nextTo [.upa, .para]) (chain q.left))

def Retained (q : Query) : Prop :=
  Movement q ∧ ((¬ ∃ w, Before q w) ∨ Before q .upa ∨ Before q .para)

-- coverage: 1.3.39 | exactRetention | Filter the 38 result by preserving bare kram and admitting only upa and parā in its prefixed branch.
-- reading: 1.3.39 | exactRetention | Kāśikā's upasarganiyama carries all three meanings of 38, leaving unprefixed kram unaffected | Full result of 38 computed on the same analysis, with para denoting parā | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactRetention : RuleExact "1.3.39" retain Retained := by
  constructor
  · intro q
    simp only [retain, Bool.and_eq_true, Bool.or_eq_true, exactMovement.iff_spec,
      position_iff, Position.spec, Retained]
    simp [or_and_right, exists_or]
  · exact ⟨{root := .kram, left := [.preverb .para], senses := [(0, .expansion)]}, by decide⟩
  · exact ⟨{root := .kram, left := [.preverb .sam], senses := [(0, .expansion)]}, by decide⟩

/-- Here the vārttika narrows the referent of udgamana itself. Use
the restricted reading to distinguish e.g. the moon from smoke. -/
def sunrise : Instruction := ⟨[.kram], .nextTo [.aang], .celestialRise⟩

def LuminaryRising (q : Query) : Prop :=
  Grant q ∧ q.root = .kram ∧ Before q .aang ∧ q.actor ∈ q.luminaries ∧ Means q .rise

-- coverage: 1.3.40 | exactRising | Āṅ with kram selects the middle for a luminary rising.
-- reading: 1.3.40 | exactRising | Kāśikā with its explicit jyotirudgamana qualification, excluding smoke and other nonluminaries | Parsed preverb, actor, classification of luminaries and event meaning | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactRising : RuleExact "1.3.40" (run sunrise) LuminaryRising := by
  constructor
  · intro q
    simp [run_iff, sunrise, LuminaryRising, Position.spec, Condition.spec]
  · exact ⟨{root := .kram, left := [.preverb .aang], senses := [(0, .rise)],
            luminaries := [1]}, by decide⟩
  · exact ⟨{root := .kram, left := [.preverb .aang], senses := [(0, .rise)],
            luminaries := [2]}, by decide⟩

def striding : Instruction := ⟨[.kram], .nextTo [.vi], .meanings fun _ => [.stride]⟩

def FootMotion (q : Query) : Prop :=
  Grant q ∧ q.root = .kram ∧ Before q .vi ∧ Means q .stride

-- coverage: 1.3.41 | exactStride | Vi before kram grants the middle in the stepping sense.
-- reading: 1.3.41 | exactStride | Kāśikā interprets pādaviharaṇa as moving the feet, separating this from other senses of kram | Identified preverb, root and manner of movement | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactStride : RuleExact "1.3.41" (run striding) FootMotion := by
  constructor
  · intro q
    simp [run_iff, striding, FootMotion, Position.spec, Condition.spec]
  · exact ⟨{root := .kram, left := [.preverb .vi], senses := [(0, .stride)]}, by decide⟩
  · exact ⟨{root := .kram, left := [.preverb .vi], senses := [(0, .other)]}, by decide⟩

def start : Instruction :=
  ⟨[.kram], .nextTo [.pra, .upa], .meanings fun _ => [.begin]⟩

def Inception (q : Query) : Prop :=
  Grant q ∧ q.root = .kram ∧ (Before q .pra ∨ Before q .upa) ∧ Means q .begin

-- coverage: 1.3.42 | exactStart | Kram gives the middle with pra or upa where both convey starting an action.
-- reading: 1.3.42 | exactStart | Kāśikā on equal meaning in ādikarman, excluding distinct readings of going and coming | Interpreted compound event and its verbal chain | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactStart : RuleExact "1.3.42" (run start) Inception := by
  constructor
  · intro q
    simp [run_iff, start, Inception, Position.spec, Condition.spec, or_and_right, exists_or]
  · exact ⟨{root := .kram, left := [.preverb .upa], senses := [(0, .begin)]}, by decide⟩
  · exact ⟨{root := .kram, left := [.preverb .upa], senses := [(0, .other)]}, by decide⟩

/-- Test for an earlier obligation independently of the candidate.
Testing the proposed affix directly against 38 would miss a required
middle precisely when given a parasmaipada candidate. -/
def alternatives (q : Query) : List Pada :=
  if select ⟨[.kram], .bare, .plain⟩ q = some .atmane ∧ select movements q = none
  then [.atmane, .parasmai] else []

def OpenKram (q : Query) : Prop :=
  q.use = .agent ∧ q.root = .kram ∧ (¬ ∃ w, Before q w) ∧ ¬ ThreeSenses q

private theorem selects (i : Instruction) (q : Query) :
    select i q = some .atmane ↔ q.use = .agent ∧ q.root ∈ i.roots ∧
      i.position.spec q ∧ i.condition.spec q := by
  simp [select, position_iff, evaluation, and_assoc]

theorem options_iff (q : Query) (p : Pada) : p ∈ alternatives q ↔ OpenKram q := by
  have hm : select movements q = none ↔ ¬ (q.use = .agent ∧ q.root = .kram ∧ ThreeSenses q) := by
    have hn : select movements q = none ↔ ¬ select movements q = some .atmane := by
      unfold select
      split <;> simp
    rw [hn, selects]
    simp [movements, ThreeSenses, Position.spec, Condition.spec, or_and_right, exists_or]
  unfold alternatives
  split
  · rename_i h
    rw [selects, hm] at h
    simp [Position.spec, Condition.spec] at h
    obtain ⟨⟨hu, hr, hp⟩, hs⟩ := h
    have noSense : ¬ ThreeSenses q := by simpa [hu, hr] using hs
    cases p <;> simp [OpenKram, hu, hr, hp, noSense]
  · rename_i h
    refine iff_of_false (by simp) ?_
    rintro ⟨hu, hr, hp, hs⟩
    exact h ⟨(selects ..).mpr ⟨hu, by simp [hr], hp, trivial⟩, hm.mpr (fun a => hs a.2.2)⟩

def permit (q : Query) : Bool :=
  (B018.padaOf q.proposed).any fun p => decide (p ∈ alternatives q)

def OptionalKram (q : Query) : Prop :=
  OpenKram q ∧ ((∃ i, q.proposed = .ting i) ∨ q.proposed = .shatr ∨
    q.proposed = .shanac ∨ q.proposed = .kanac)

-- coverage: 1.3.43 | exactOptions | A new two-pada option arises precisely for bare kram outside the mandatory three senses.
-- reading: 1.3.43 | exactOptions | Kāśikā's aprāptavibhāṣā with the residual parasmaipada alternative and obligatory 38 excluded | Complete event and preverb analysis, proposed l-substitute classified by pada | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
theorem exactOptions : RuleExact "1.3.43" permit OptionalKram := by
  constructor
  · intro q
    unfold permit OptionalKram
    cases he : q.proposed <;> simp [B018.padaOf, options_iff]
  · exact ⟨{root := .kram, proposed := .ting 0}, by decide⟩
  · exact ⟨{root := .kram, senses := [(0, .freeCourse)], proposed := .ting 0}, by decide⟩

end Panini.Certified.Voices
