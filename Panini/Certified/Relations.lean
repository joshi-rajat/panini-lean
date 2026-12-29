import Panini.RuleExact
import Panini.Batch.B015

/-!
# Kāraka designations on an analyzed event

The numbered local contributions follow the Kāśikā at
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/04/
with the variant readings identified below. An event supplies its
participants (the kāraka domain of 1.4.23), its semantic and lexical
analysis, and the speaker's construal. Persons, things, places and
events have stable identifiers. Multiple analyses are separate inputs.

The result of a local rule is a list of alternatives. Each alternative
contains a participant and the complete bundle of names contributed by
this rule, in a fixed order. Empty output means the rule makes no
assignment. Independent grounds, optional extra vārttikas, case
realization and global resolution of competing names are separate.
Thus a candidate may qualify at a general step and receive another
designation at a more specific step.
-/

namespace Panini.Certified.Relations

open Panini.Batch
open B015 (Role Scene)

/-- Controls express subordination in the speaker's presentation of the
event. The graph describes actual dependencies, not grammatical labels.
A pot can therefore be construed as the principal participant. Objects
and locations, when used, are readings from earlier stages. -/
structure Target where
  scene : Scene
  x : Nat
  names : List Role

def offer (t : Target) (xs : List Nat) (alternatives : List (List Role)) : Bool :=
  ((xs.filter fun x => t.scene.participants.contains x).flatMap fun x =>
    alternatives.map fun ns => (x,ns)).contains (t.x, t.names)

def Receives (t : Target) (r : Role) : Prop :=
  t.x ∈ t.scene.participants ∧ t.names = [r]

theorem offer_iff (t : Target) (xs : List Nat) (ns : List (List Role)) :
    offer t xs ns ↔ t.x ∈ xs ∧ t.x ∈ t.scene.participants ∧ t.names ∈ ns := by
  simp [offer, List.mem_flatMap, and_assoc]
  constructor
  · rintro ⟨x, h, ha, hn, rfl⟩
    exact ⟨h, ha, hn⟩
  · rintro ⟨h, ha, hn⟩
    exact ⟨_, h, ha, hn, rfl⟩

def agents (s : Scene) : List Nat :=
  s.participants.filter fun x => B015.baseAgent s x == some .kartr

def Principal (s : Scene) (x : Nat) :=
  x ∈ s.participants ∧ ∀ y, (y,x) ∉ s.controls

theorem agents_iff (s : Scene) (x : Nat) : x ∈ agents s ↔ Principal s x := by
  simp [agents, B015.independent_agent, Principal]

def agentRun (t : Target) := offer t (agents t.scene) [[.kartr]]

def agentSpec (t : Target) : Prop :=
  Principal t.scene t.x ∧ t.names = [.kartr]

private def pair : Scene := {participants := [1,2], controls := [(1,2)]}
private def atTwo (r : Role) : Target := ⟨pair,2,[r]⟩

-- coverage: 1.4.54 | exactAgent | Assign kartṛ to every event participant presented as independent, without an animacy restriction.
-- reading: 1.4.54 | exactAgent | Kāśikā on svatantraḥ as principal and not subordinate in bringing about the action | Full participants and speaker-construed dependence relation for this action, candidate and proposed names | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/04/
theorem exactAgent : RuleExact "1.4.54" agentRun agentSpec := by
  refine ⟨?_, ⟨⟨pair,1,[.kartr]⟩, rfl⟩, ⟨atTwo .kartr, rfl⟩⟩
  intro t
  simp [agentRun, offer_iff, agentSpec, agents_iff, Principal, and_assoc, and_left_comm,
    and_comm]

/-!
### Relational evidence

Input edges are directed and event-indexed. For instruction, production
and claims they point from learner to instructor, product to cause and
debtor to owner of the claim respectively. Other edges run from
stimulus to experiencer, agent to intended audience or desired object,
donated thing to intended possessor, and angry actor to target.
A verbal sense covers *all* uses with that meaning regardless of root.
A root test instead checks the normalized grammatical entry.
-/

inductive Lexeme where
  | slagh | hnu | stha | sap | dharayati | sprh | krudh | druh | radh | iks
  | shru | grnati | div | shi | asSit | vasDwelling | vasFast | bhu | kash | other
  deriving DecidableEq, Repr

inductive Sense where
  | study | birth | manifestation | give | please | anger | injure | envy | denigrate
  | promise | encourage | other
  deriving DecidableEq, Repr

inductive Link where
  | taughtBy | material | assistingCause | plannedOwner | delights
  | intendsToInform | owesTo | desires | resents | other
  deriving DecidableEq, Repr

structure Edge where
  event : Nat
  source : Nat
  link : Link
  dest : Nat
  deriving DecidableEq, Repr

/-- The preverb list runs from nearest to outermost. Only genuine
upasargas construed with the base occur here, using pre-sandhi
keys such as ā for āṅ. Verbal augments are part of the base. -/
structure Context where
  target : Target
  event : Nat := 0
  root : Lexeme := .other
  sense : Sense := .other
  preverbs : List String := []
  facts : List Edge := []
  discipline : Bool := false

def seek (c : Context) (heads : List Nat) (ls : List Link) :=
  (c.facts.filter fun e => e.event == c.event && heads.contains e.source &&
    ls.contains e.link).map Edge.dest

def via (c : Context) (ls : List Link) :=
  seek c (agents c.target.scene) ls

def By (c : Context) (k : Link) : Prop :=
  ∃ a, Principal c.target.scene a ∧ ⟨c.event,a,k,c.target.x⟩ ∈ c.facts

theorem seek_iff (c : Context) (heads : List Nat) (ls : List Link) (x : Nat) :
    x ∈ seek c heads ls ↔
      ∃ k ∈ ls, ∃ a ∈ heads, Edge.mk c.event a k x ∈ c.facts := by
  simp only [seek, List.mem_map, List.mem_filter, Bool.and_eq_true, List.contains_iff_mem,
    beq_iff_eq]
  constructor
  · rintro ⟨⟨e,a,k,b⟩, ⟨he,⟨⟨h,h'⟩,hk⟩⟩,hx⟩
    change e = c.event at h
    change b = x at hx
    subst e b
    exact ⟨k,hk,a,h',he⟩
  · rintro ⟨k,hk,a,ha,he⟩
    exact ⟨⟨_,_,_,_⟩,⟨he,⟨⟨rfl,ha⟩,hk⟩⟩,rfl⟩

def assign (c : Context) (guard : Bool) (ks : List Link) (r : Role) :=
  if guard then offer c.target (via c ks) [[r]] else false

theorem assign_iff (c : Context) (b : Bool) (ks : List Link) (r : Role) :
    assign c b ks r ↔ b ∧ (∃ k ∈ ks, By c k) ∧ Receives c.target r := by
  cases b <;> simp [assign, Receives, offer_iff, via, seek_iff, agents_iff, By]

private def sample (k : Link) (r : Role := .sampradana) : Context :=
  {target := atTwo r, facts := [⟨0,1,k,2⟩]}

def instructor (c : Context) :=
  assign c (c.sense == .study && c.discipline) [.taughtBy] .apadana

def instructorSpec (c : Context) : Prop :=
  c.sense = .study ∧ c.discipline ∧ By c .taughtBy ∧ Receives c.target .apadana

-- coverage: 1.4.29 | exactInstructor | An instructor of the learner receives apādāna only in regulated acquisition of knowledge.
-- reading: 1.4.29 | exactInstructor | Kāśikā on ākhyātopayoge taking upayoga as study under discipline, excluding mere listening | Event kind, observance of study rules, learner-teacher links and proposed designation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/04/
theorem exactInstructor : RuleExact "1.4.29" instructor instructorSpec := by
  refine ⟨?_, ⟨{sample .taughtBy .apadana with sense := .study, discipline := true},rfl⟩,
    ⟨{sample .taughtBy .apadana with sense := .study},rfl⟩⟩
  intro c
  simp [instructor, assign_iff, instructorSpec, and_assoc]

def origin (c : Context) :=
  assign c (c.sense == .birth) [.material,.assistingCause] .apadana

def originSpec (c : Context) : Prop :=
  c.sense = .birth ∧ (By c .material ∨ By c .assistingCause) ∧ Receives c.target .apadana

-- coverage: 1.4.30 | exactOrigin | Both material and cooperating causes of the participant coming into existence receive apādāna.
-- reading: 1.4.30 | exactOrigin | Nyāsa on janikartuḥ prakṛtiḥ including upādāna and sahakārin causes, with jani denoting birth | Birth or production sense, actor dependencies, underlying causal relations and proposed designation | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.30.htm
theorem exactOrigin : RuleExact "1.4.30" origin originSpec := by
  refine ⟨?_, ⟨{sample .assistingCause .apadana with sense := .birth},rfl⟩,
    ⟨{sample .material .apadana with sense := .manifestation},rfl⟩⟩
  intro c
  simp [origin, assign_iff, originSpec, or_and_right, exists_or]

/-- A complete chronological record for the manifestation under analysis.
Group simultaneous sites for a given subject in a single observation. -/
abbrev Record := List (Nat × List Nat)

def firstSites (a : Nat) : Record → List Nat
  | [] => []
  | (x,ss) :: tail => if a = x then ss else firstSites a tail

theorem firstSites_iff (a x : Nat) (log : Record) :
    x ∈ firstSites a log ↔
      ∃ pre : Record, ∃ ss tail, log = pre ++ (a,ss) :: tail ∧
        a ∉ pre.map Prod.fst ∧ x ∈ ss := by
  constructor
  · induction log with
    | nil => simp [firstSites]
    | cons h t ih =>
      rcases h with ⟨b,sites⟩
      rw [firstSites]
      split
      · rintro hx
        subst b
        exact ⟨[],sites,t,rfl,by simp,hx⟩
      · rename_i hne
        intro hi
        obtain ⟨pre,ss,tl,rfl,hpre,hx⟩ := ih hi
        exact ⟨(b,sites) :: pre,ss,tl,rfl,by simp [hne,hpre],hx⟩
  · rintro ⟨pre,ss,t,rfl,hp,hx⟩
    induction pre with
    | nil => simpa [firstSites] using hx
    | cons h t ih =>
      rcases h with ⟨b,sites⟩
      simp only [List.map_cons, List.mem_cons, not_or] at hp
      simpa [firstSites,hp.1] using ih hp.2

def manifest (q : Context × Record) :=
  if q.1.root == .bhu && q.1.sense == .manifestation then
    offer q.1.target ((agents q.1.target.scene).flatMap fun a => firstSites a q.2) [[.apadana]]
  else false

def manifestSpec (q : Context × Record) : Prop :=
  let t := q.1.target
  q.1.root = .bhu ∧ q.1.sense = .manifestation ∧
    (∃ a, Principal t.scene a ∧ ∃ pre : Record, ∃ ss tail, q.2 = pre ++ (a,ss) :: tail ∧
      a ∉ pre.map Prod.fst ∧ t.x ∈ ss) ∧ Receives t .apadana

private def visible : Context :=
  {target := atTwo .apadana, root := .bhu, sense := .manifestation, preverbs := ["pra"]}

/-- Bālamanoramā contrasts prakāśate with prabhavati. Even at the
same initial place and on the same visibility reading, pra-kāś does
not obtain this designation from 1.4.31. -/
theorem appearanceContrast :
    manifest (visible,[(1,[2])]) = true ∧
    manifest ({visible with root := .kash},[(1,[2])]) = false := by
  exact ⟨rfl,rfl⟩

-- coverage: 1.4.31 | exactAppearance | Assign apādāna to the first manifestation sites of the subject of bhū, excluding later sites and other roots.
-- reading: 1.4.31 | exactAppearance | Kāśikā and Nyāsa on first appearance rather than causal origin, with Bālamanoramā on the root restriction | Root identity and sense, complete chronological observations grouped by subject and time, participants and proposed names | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.31.htm
theorem exactAppearance : RuleExact "1.4.31" manifest manifestSpec := by
  refine ⟨?_, ⟨(visible,[(8,[9]),(1,[2])]),rfl⟩, ⟨(visible,[(1,[9]),(1,[2])]),rfl⟩⟩
  rintro ⟨c,log⟩
  by_cases hr : c.root = .bhu <;> by_cases h : c.sense = .manifestation <;>
    simp [manifest, hr, h, offer_iff, List.mem_flatMap, agents_iff, firstSites_iff,
      Receives, manifestSpec]

/-- The semantic donor's plan associates a particular donated object
with its intended possessor. This is the narrower dāna interpretation
of the sūtra, before the separate kriyāgrahaṇa supplement. -/
def gift (c : Context) :=
  if c.sense == .give then
    offer c.target (seek c c.target.scene.objects [.plannedOwner]) [[.sampradana]]
  else false

def giftSpec (c : Context) : Prop :=
  c.sense = .give ∧
  (∃ item ∈ c.target.scene.objects, Edge.mk c.event item .plannedOwner c.target.x ∈ c.facts) ∧
  Receives c.target .sampradana

private def donated : Context :=
  {target := ⟨{participants := [1,2,3],controls := [(1,2),(1,3)],objects := [3]},2,[.sampradana]⟩,
   sense := .give, facts := [⟨0,3,.plannedOwner,2⟩]}

-- coverage: 1.4.32 | exactGift | For giving, designate the person intended to possess the very object given as sampradāna.
-- reading: 1.4.32 | exactGift | Kāśikā's dadātikarma reading of karmaṇā yam abhipraiti, before the separate action extension | Giving sense, objects of the event, intended ownership in the giver's plan and proposed labels | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/04/
theorem exactGift : RuleExact "1.4.32" gift giftSpec := by
  refine ⟨?_, ⟨donated,rfl⟩, ⟨{donated with facts := [⟨0,1,.plannedOwner,2⟩]},rfl⟩⟩
  intro c
  by_cases h : c.sense = .give <;> simp [gift, offer_iff, seek_iff, giftSpec, Receives, h]

def pleasing (c : Context) :=
  if c.sense == .please then
    offer c.target (seek c ((agents c.target.scene).filter (· != c.target.x)) [.delights])
      [[.sampradana]]
  else false

def pleasingSpec (c : Context) : Prop :=
  c.sense = .please ∧
  (∃ stimulus, Principal c.target.scene stimulus ∧ stimulus ≠ c.target.x ∧
    Edge.mk c.event stimulus .delights c.target.x ∈ c.facts) ∧ Receives c.target .sampradana

-- coverage: 1.4.33 | exactPleasure | Across all ruci synonyms, select the experiencer of pleasure brought about by a distinct stimulus acting as kartṛ.
-- reading: 1.4.33 | exactPleasure | Kāśikā on rucyarthānām with anyakartṛka desire, excluding unrelated locations and other senses | Meaning of the current verb, stimulus and experiencer links, dependencies and proposed labels | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/04/
theorem exactPleasure : RuleExact "1.4.33" pleasing pleasingSpec := by
  refine ⟨?_, ⟨{sample .delights with sense := .please},rfl⟩,
    ⟨{sample .delights with sense := .please, event := 1},rfl⟩⟩
  intro c
  by_cases h : c.sense = .please <;>
    simp [pleasing, offer_iff, seek_iff, pleasingSpec, Receives, h, agents_iff, and_assoc]

def audience (c : Context) :=
  assign c ([Lexeme.slagh,.hnu,.stha,.sap].contains c.root) [.intendsToInform] .sampradana

def audienceSpec (c : Context) : Prop :=
  (c.root = .slagh ∨ c.root = .hnu ∨ c.root = .stha ∨ c.root = .sap) ∧
    By c .intendsToInform ∧ Receives c.target .sampradana

-- coverage: 1.4.34 | exactAudience | Give sampradāna to the intended audience of the very act of ślāgh, hnuṅ, sthā or śap.
-- reading: 1.4.34 | exactAudience | Kāśikā on jñīpsyamāna as the person one intends to inform, regardless of actual reception | Lexical entry and event-specific communication intentions of the actor, candidate and names | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/04/
theorem exactAudience : RuleExact "1.4.34" audience audienceSpec := by
  refine ⟨?_, ⟨{sample .intendsToInform with root := .sap},rfl⟩,
    ⟨{sample .intendsToInform with root := .sap, event := 3},rfl⟩⟩
  intro c
  simp [audience, audienceSpec, assign_iff]

/-- owesTo is a current debt owed to the owner of the funds. The
relation allows several creditors, any amount, and any repayment history. -/
def credit (c : Context) := assign c (c.root == .dharayati) [.owesTo] .sampradana

def creditSpec (c : Context) : Prop :=
  c.root = .dharayati ∧ By c .owesTo ∧ Receives c.target .sampradana

-- coverage: 1.4.35 | exactCreditor | Select the owner of the claim against the debtor in a dhārayati construction as sampradāna.
-- reading: 1.4.35 | exactCreditor | Kāśikā on dhārer uttamarṇaḥ taking the creditor as owner and lender | Grammatical verb identity, current directed debts of this event, dependencies, candidate and labels | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/04/
theorem exactCreditor : RuleExact "1.4.35" credit creditSpec := by
  refine ⟨?_, ⟨{sample .owesTo with root := .dharayati},rfl⟩,
    ⟨{sample .owesTo with root := .dharayati, facts := [⟨0,2,.owesTo,1⟩]},rfl⟩⟩
  intro c
  simp [credit, creditSpec, assign_iff]

def longing (c : Context) := assign c (c.root == .sprh) [.desires] .sampradana

def longingSpec (c : Context) : Prop :=
  c.root = .sprh ∧ By c .desires ∧ Receives c.target .sampradana

-- coverage: 1.4.36 | exactLonging | Spṛh assigns sampradāna to the target of the actor's desire, before the independent maximal-goal rule.
-- reading: 1.4.36 | exactLonging | Kāśikā on spṛher īpsitaḥ, local intended-object grant prior to 49 as discussed by Nyāsa | Curādi spṛh identity, desires distinguished from mere topics, event and proposed designation | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.36.htm
theorem exactLonging : RuleExact "1.4.36" longing longingSpec := by
  refine ⟨?_, ⟨{sample .desires with root := .sprh},rfl⟩,
    ⟨{sample .other with root := .sprh},rfl⟩⟩
  intro c
  simp [longing, longingSpec, assign_iff]

/-- Direct anger, injury, envy and finding faults in merits are the
four semantic classes. Injury and the other derivative senses require
actual anger directed at the candidate. A protective concern or an
unrelated injury supplies no such edge. -/
def hostility (c : Context) :=
  assign c ([Sense.anger,.injure,.envy,.denigrate].contains c.sense) [.resents] .sampradana

def Hostile (c : Context) : Prop :=
  c.sense = .anger ∨ c.sense = .injure ∨ c.sense = .envy ∨ c.sense = .denigrate

def hostilitySpec (c : Context) : Prop :=
  Hostile c ∧ By c .resents ∧ Receives c.target .sampradana

-- coverage: 1.4.37 | exactAnger | The target of directed anger takes sampradāna with all verbs of the four meanings before the prefixed exception.
-- reading: 1.4.37 | exactAnger | Kāśikā on krudhādi-artha including synonyms, requiring actual anger even with envy or fault-finding | Verbal sense, actor and target of resentment, connected participants and proposed names | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/04/
theorem exactAnger : RuleExact "1.4.37" hostility hostilitySpec := by
  refine ⟨?_, ⟨{sample .resents with sense := .denigrate},rfl⟩,
    ⟨{sample .other with sense := .envy},rfl⟩⟩
  intro c
  simp [hostility, hostilitySpec, Hostile, assign_iff]

/-- Reconstruct the earlier candidate before changing its name.
The exceptional root list here is lexical, unlike the senses in 37. -/
def replaceAnger (c : Context) :=
  let candidate := {c with target := {c.target with names := [.sampradana]}}
  if hostility candidate && [Lexeme.krudh,.druh].contains c.root && !c.preverbs.isEmpty then
    c.target.names == [.karman]
  else false

def replaceSpec (c : Context) : Prop :=
  (c.root = .krudh ∨ c.root = .druh) ∧ (∃ p ps, c.preverbs = p :: ps) ∧
    Hostile c ∧ By c .resents ∧ Receives c.target .karman

private def prefix_exists (ps : List String) : ps ≠ [] ↔ ∃ p tail, ps = p :: tail := by
  cases ps <;> simp

-- coverage: 1.4.38 | exactPrefixed | Replace the preceding anger designation by karman for prefixed krudh and druh themselves.
-- reading: 1.4.38 | exactPrefixed | Kāśikā on krudhadruhor upasṛṣṭayoḥ retaining the anger target of 37 and restricting the roots | Lexical base, upasarga sequence, same argument graph as 37 and proposed replacement | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/04/
theorem exactPrefixed : RuleExact "1.4.38" replaceAnger replaceSpec := by
  refine ⟨?_,
    ⟨{sample .resents .karman with root := .druh, sense := .injure, preverbs := ["abhi"]},rfl⟩,
    ⟨{sample .resents .karman with root := .druh, sense := .injure},rfl⟩⟩
  intro c
  simp [replaceAnger, replaceSpec, exactAnger.iff_spec, hostilitySpec, By, Hostile,
    Receives, ← prefix_exists, and_assoc, and_comm, and_left_comm]

inductive Topic where
  | auspiciousness | other
  deriving DecidableEq, Repr

/-- Each inquiry links to the responsive examination. The last field
identifies the subject whose good or bad fortune is asked about. -/
structure Enquiry where
  event : Nat
  topic : Topic
  subject : Nat

def fortune (q : Context × List Enquiry) :=
  let c := q.1
  if [Lexeme.radh,.iks].contains c.root then
    offer c.target ((q.2.filter fun e => e.topic == .auspiciousness &&
      e.event == c.event).map Enquiry.subject) [[.sampradana]]
  else false

def fortuneSpec (q : Context × List Enquiry) : Prop :=
  let c := q.1
  (c.root = .radh ∨ c.root = .iks) ∧
    (∃ e ∈ q.2, e.event = c.event ∧ e.topic = .auspiciousness ∧ e.subject = c.target.x) ∧
    Receives c.target .sampradana

private def diviner : Context := {target := atTwo .sampradana, root := .iks}

-- coverage: 1.4.39 | exactFortune | With rādh or īkṣ the sampradāna is the person whose good or bad fortune is being investigated in response to a question.
-- reading: 1.4.39 | exactFortune | Kāśikā on yasya vipraśnaḥ distinguishing the person asked about from the investigator | Lexical entry, linked questions with topic and subject IDs, participants and proposed names | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/04/
theorem exactFortune : RuleExact "1.4.39" fortune fortuneSpec := by
  refine ⟨?_, ⟨(diviner,[⟨0,.auspiciousness,2⟩]),rfl⟩,
    ⟨(diviner,[⟨0,.auspiciousness,1⟩]),rfl⟩⟩
  rintro ⟨c,l⟩
  unfold fortune
  dsimp only
  split <;> rename_i h <;> simp at h <;>
    simp [fortuneSpec, offer_iff, Receives, h, and_assoc, and_left_comm, and_comm]

/-! ### The earlier actor as recipient

A cue records an earlier action and the reply it motivates. The request
class includes all prompting of a commitment. The recitation class is
the preceding utterance that elicits the encouraging response. A speech
act of another kind has no such class. The responding actor and cue's
actor come from different scenes. Times are ordinal positions. -/

structure Cue where
  scene : Scene
  reply : Nat
  time : Nat
  kind : Option B015.Initiation

structure Reply where
  action : Context
  time : Nat
  cues : List Cue

def answer (q : Reply) (root : Lexeme) (sense : Sense) (kind : B015.Answer) : Bool :=
  let c := q.action
  let prior := q.cues.any fun a =>
    a.reply == c.event && a.kind.any fun k =>
      B015.priorRole a.scene a.time q.time c.target.x k kind
        (c.preverbs.headD "") == some .sampradana
  c.root == root && c.sense == sense && prior &&
    (agents c.target.scene).any (· != c.target.x) &&
    offer c.target [c.target.x] [[.sampradana]]

def Prompted (q : Reply) (k : B015.Initiation) : Prop :=
  ∃ a ∈ q.cues, a.reply = q.action.event ∧ a.kind = some k ∧ a.time < q.time ∧
    Principal a.scene q.action.target.x

def Response (q : Reply) : Prop :=
  let t := q.action.target
  (∃ y, Principal t.scene y ∧ y ≠ t.x) ∧ Receives t .sampradana

def promiseRun (q : Reply) := answer q .shru .promise .shru
def reciteRun (q : Reply) := answer q .grnati .encourage .gr

def promiseSpec (q : Reply) : Prop :=
  q.action.root = .shru ∧ q.action.sense = .promise ∧
  (q.action.preverbs.head? = some "prati" ∨ q.action.preverbs.head? = some "ā") ∧
    Prompted q .request ∧ Response q

def reciteSpec (q : Reply) : Prop :=
  q.action.root = .grnati ∧ q.action.sense = .encourage ∧
  (q.action.preverbs.head? = some "anu" ∨ q.action.preverbs.head? = some "prati") ∧
    Prompted q .recitation ∧ Response q

private theorem promise_cue (a : Cue) (t x : Nat) (p : String) :
    a.kind.any (fun k => B015.priorRole a.scene a.time t x k .shru p == some .sampradana) ↔
    a.kind = some .request ∧ a.time < t ∧ Principal a.scene x ∧ (p = "prati" ∨ p = "ā") := by
  cases a.kind with
  | none => simp
  | some k =>
    cases k with
    | request => simp [B015.promise_recipient, Principal]
    | recitation => simp [B015.priorRole]

private theorem recite_cue (a : Cue) (t x : Nat) (p : String) :
    a.kind.any (fun k => B015.priorRole a.scene a.time t x k .gr p == some .sampradana) ↔
    a.kind = some .recitation ∧ a.time < t ∧ Principal a.scene x ∧ (p = "anu" ∨ p = "prati") := by
  cases a.kind with
  | none => simp
  | some k =>
    cases k with
    | request => simp [B015.priorRole]
    | recitation => simp [B015.reciter_recipient, Principal]

private def exchange (kind : B015.Initiation) (r : Lexeme) (s : Sense) (p : String) : Reply :=
  {action := {target := atTwo .sampradana, root := r, sense := s, preverbs := [p]},
   time := 1, cues := [⟨{participants := [2], controls := []},0,0,some kind⟩]}

private theorem preverbs (ps : List String) (p : String) (hp : p ≠ "") :
    ps.headD "" = p ↔ ps.head? = some p := by
  cases ps <;> simp [Ne.symm hp]

-- coverage: 1.4.40 | exactPromise | In a prati or āṅ promise with śru, designate the earlier prompting actor as sampradāna of the response.
-- reading: 1.4.40 | exactPromise | Kāśikā on pūrvasya kartā taking a commitment elicited by another's earlier action | Lexical and sense analysis, preverb chain, linked speech events, order and speaker dependency graphs | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/04/
theorem exactPromise : RuleExact "1.4.40" promiseRun promiseSpec := by
  refine ⟨?_, ⟨exchange .request .shru .promise "ā",rfl⟩,
    ⟨exchange .recitation .shru .promise "prati",rfl⟩⟩
  intro q
  simp only [promiseRun, answer, Bool.and_eq_true, beq_iff_eq, offer_iff, List.any_eq_true,
    promise_cue, agents_iff, preverbs _ "prati" (by decide), preverbs _ "ā" (by decide)]
  by_cases h : q.action.preverbs.head? = some "prati" ∨ q.action.preverbs.head? = some "ā" <;>
    simp [promiseSpec, Response, Prompted, Receives, h, and_assoc]

-- coverage: 1.4.41 | exactReciter | With anu or prati and gṛṇāti in encouragement choose the earlier reciter as sampradāna.
-- reading: 1.4.41 | exactReciter | Kāśikā retaining the prior actor in the śaṃsana and encouragement construction | Recitation and reply events, times, lexical entry and upasargas, connected actors and proposed names | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/04/
theorem exactReciter : RuleExact "1.4.41" reciteRun reciteSpec := by
  refine ⟨?_, ⟨exchange .recitation .grnati .encourage "anu",rfl⟩,
    ⟨exchange .recitation .grnati .encourage "ā",rfl⟩⟩
  intro q
  simp only [reciteRun, answer, Bool.and_eq_true, beq_iff_eq, offer_iff, List.any_eq_true,
    recite_cue, agents_iff, preverbs _ "prati" (by decide), preverbs _ "anu" (by decide)]
  by_cases h : q.action.preverbs.head? = some "anu" ∨ q.action.preverbs.head? = some "prati" <;>
    simp [reciteSpec, Response, Prompted, Receives, h, and_assoc]

/-!
### Means, gambling and temporary engagement

Ranks are the speaker's ordinal construal of contribution to the result.
Zero records no positive contribution. A maximal rank is computed over
all participating factors, so outsiders never determine the comparison.
Each tied maximum qualifies. The same calculation can be reused for
the actor's priorities, with an independently supplied ranking.

On div we follow the Tattvabodhinī's samuccaya reading. One power
bears *both* names, even though later case realization can vary. For
parikrayaṇa the two roles are genuinely alternative. A specified term
is required. Consideration includes wages, pledges and similar means.
-/

abbrev Scale := Nat → Nat

def leaders (t : Target) (f : Scale) :=
  t.scene.participants.filter (B015.prominent t.scene.participants f)

def Maximal (t : Target) (f : Scale) : Prop :=
  t.x ∈ t.scene.participants ∧ f t.x ≠ 0 ∧
    ∀ y ∈ t.scene.participants, f y ≤ f t.x

theorem leaders_iff (t : Target) (f : Scale) :
    t.x ∈ leaders t f ↔ Maximal t f := by
  simp [leaders, B015.prominent, B015.peak_le, Maximal, Nat.pos_iff_ne_zero]

theorem ranked_iff (t : Target) (f : Scale) (ns : List (List Role)) :
    offer t (leaders t f) ns ↔ Maximal t f ∧ t.names ∈ ns := by
  rw [offer_iff, leaders_iff]
  exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,h.1.1,h.2⟩⟩

def instrument (q : Target × Scale) :=
  offer q.1 (leaders q.1 q.2) [[.karana]]

def instrumentSpec (q : Target × Scale) : Prop :=
  Maximal q.1 q.2 ∧ q.1.names = [.karana]

-- coverage: 1.4.42 | exactInstrument | Compute the positive maxima for the speaker's ordering of causal assistance and grant karaṇa exactly to those participants.
-- reading: 1.4.42 | exactInstrument | Kāśikā on sādhakatama as the most helpful in effecting the action as construed by the speaker | Participants and arbitrary ordinal comparison ranks, with zero for absence of efficacy, candidate and names | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/04/
theorem exactInstrument : RuleExact "1.4.42" instrument instrumentSpec := by
  refine ⟨?_, ⟨(atTwo .karana,id),rfl⟩, ⟨(atTwo .karana,fun _ => 0),rfl⟩⟩
  intro q
  simp [instrument, instrumentSpec, ranked_iff]

def divRun (q : Context × Scale) :=
  if q.1.root == .div then
    offer q.1.target (leaders q.1.target q.2) [[.karana,.karman]]
  else false

def divSpec (q : Context × Scale) : Prop :=
  q.1.root = .div ∧ Maximal q.1.target q.2 ∧ q.1.target.names = [.karana,.karman]

private def dice : Context := {target := ⟨pair,2,[.karana,.karman]⟩, root := .div}

-- coverage: 1.4.43 | exactDiv | For div assign karman and karaṇa together to the most effective factor, retaining the 42 comparison.
-- reading: 1.4.43 | exactDiv | Tattvabodhinī on divaḥ karma ca reading ca as coexistence of designations on one power | Div identity, participants and speaker's efficacy ranks, proposed bundle in karaṇa then karman order | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.43.htm
theorem exactDiv : RuleExact "1.4.43" divRun divSpec := by
  refine ⟨?_, ⟨(dice,id),rfl⟩, ⟨({dice with target := atTwo .karman},id),rfl⟩⟩
  intro q
  by_cases h : q.1.root = .div <;> simp [divRun, divSpec, ranked_iff, h]

inductive Duration where
  | fixed (term : Nat)
  | indefinite | permanent
  deriving DecidableEq

inductive ExchangeType where
  | forConsideration (period : Duration)
  | other
  deriving DecidableEq

structure Acquisition where
  target : Target
  basis : ExchangeType
  efficacy : Scale

def hire (a : Acquisition) :=
  match a.basis with
  | .forConsideration (.fixed (_+1)) =>
    offer a.target (leaders a.target a.efficacy) [[.karana],[.sampradana]]
  | _ => false

def hireSpec (a : Acquisition) : Prop :=
  (∃ n, 0 < n ∧ a.basis = .forConsideration (.fixed n)) ∧
  Maximal a.target a.efficacy ∧
    (a.target.names = [.sampradana] ∨ a.target.names = [.karana])

-- coverage: 1.4.44 | exactHire | A fixed-term engagement for consideration permits sampradāna instead of karaṇa for the most effective factor.
-- reading: 1.4.44 | exactHire | Kāśikā and Nyāsa on parikrayaṇa including compensation such as a pledge, excluding outright purchase | Kind and duration of acquisition in ordered units, efficacy rankings and proposed role bundle | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.44.htm
theorem exactHire : RuleExact "1.4.44" hire hireSpec := by
  refine ⟨?_, ⟨⟨atTwo .sampradana,.forConsideration (.fixed 1),id⟩,rfl⟩,
    ⟨⟨atTwo .sampradana,.forConsideration .permanent,id⟩,rfl⟩⟩
  rintro ⟨t,kind,f⟩
  cases kind with
  | other => simp [hire, hireSpec]
  | forConsideration d =>
    cases d with
    | fixed n => cases n <;> simp [hire, hireSpec, ranked_iff, or_comm]
    | _ => simp [hire, hireSpec]

/-!
### Support and reassignment

The scene's location edges record supports of the action through its
bearers. They can be abstract or spatial. Merely mentioning a place in
the discourse supplies no edge. Only supports reached through a kartṛ
or a karman enter the test. The lexical exceptions change the name on
that same site. For vas distinguish the dwelling entry from fasting in
the explicit supplement to 48. We make no claim for abhini-viś here,
since the distribution of its restricted option needs a further analysis.
-/

def sites (s : Scene) :=
  (s.locations.filter fun edge =>
    (agents s ++ s.objects).contains edge.1).map Prod.snd

def Support (t : Target) : Prop :=
  ∃ bearer, (Principal t.scene bearer ∨ bearer ∈ t.scene.objects) ∧
    (bearer,t.x) ∈ t.scene.locations

def locus (t : Target) := offer t (sites t.scene) [[.adhikarana]]

def locusSpec (t : Target) : Prop :=
  Support t ∧ Receives t .adhikarana

private def supported (r : Role) : Target :=
  ⟨{pair with locations := [(1,2)]},2,[r]⟩

theorem site_iff (t : Target) : t.x ∈ sites t.scene ↔ Support t := by
  simp [sites, List.mem_map, Prod.exists, agents_iff, Support, and_comm]

-- coverage: 1.4.45 | exactSupport | A participant supporting the action through its agent or object receives adhikaraṇa before specialized promotion.
-- reading: 1.4.45 | exactSupport | Kāśikā on ādhāra as support mediated by one of the two possible bearers of action | Action-relative support edges, object occurrences and principal dependencies, candidate and proposed labels | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/04/
theorem exactSupport : RuleExact "1.4.45" locus locusSpec := by
  refine ⟨?_, ⟨supported .adhikarana,rfl⟩, ⟨atTwo .adhikarana,rfl⟩⟩
  intro t
  simp [locus, locusSpec, offer_iff, site_iff, Receives]

def promote (roots : List Lexeme) (ps : List String) (c : Context) : Bool :=
  let t := c.target
  roots.contains c.root && c.preverbs.head?.any ps.contains &&
    locus {t with names := [.adhikarana]} && t.names == [.karman]

theorem promote_iff (roots : List Lexeme) (ps : List String) (c : Context) :
    promote roots ps c ↔ c.root ∈ roots ∧
      (∃ p ∈ ps, c.preverbs.head? = some p) ∧ Support c.target ∧ Receives c.target .karman := by
  simp only [promote, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq,
    exactSupport.iff_spec, locusSpec, Receives]
  cases c.preverbs.head? <;> simp [Support, and_assoc]

def postureSpec (c : Context) : Prop :=
  (c.root = .shi ∨ c.root = .stha ∨ c.root = .asSit) ∧
    c.preverbs.head? = some "adhi" ∧ Support c.target ∧ Receives c.target .karman

-- coverage: 1.4.46 | exactPosture | Replace the support's adhikaraṇa by karman for adhi before śīṅ, sthā and ās.
-- reading: 1.4.46 | exactPosture | Kāśikā on adhiśīṅsthāsām inheriting the support relation from 45 | Identified verbal entries, inner-first preverb sequence and the same event support data used by 45 | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/04/
theorem exactPosture : RuleExact "1.4.46" (promote [.shi,.stha,.asSit] ["adhi"]) postureSpec := by
  refine ⟨?_, ⟨{target := supported .karman, root := .asSit, preverbs := ["adhi"]},rfl⟩,
    ⟨{target := supported .adhikarana, root := .asSit, preverbs := ["adhi"]},rfl⟩⟩
  intro c
  simp [promote_iff, postureSpec]

def resideSpec (c : Context) : Prop :=
  c.root = .vasDwelling ∧
  (c.preverbs.head? = some "upa" ∨ c.preverbs.head? = some "anu" ∨
    c.preverbs.head? = some "adhi" ∨ c.preverbs.head? = some "ā") ∧
  Support c.target ∧ Receives c.target .karman

-- coverage: 1.4.48 | exactResidence | Promote a support to karman with vas after upa, anu, adhi or āṅ, excluding fasting.
-- reading: 1.4.48 | exactResidence | Kāśikā on upānvadhyāṅvasaḥ including its express aśyartha prohibition | Vas of residence distinguished from the fasting use, preverb sequence, support graph and candidate names | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.48.htm
theorem exactResidence : RuleExact "1.4.48" (promote [.vasDwelling] ["upa","anu","adhi","ā"]) resideSpec := by
  refine ⟨?_, ⟨{target := supported .karman, root := .vasDwelling, preverbs := ["upa"]},rfl⟩,
    ⟨{target := supported .karman, root := .vasFast, preverbs := ["upa"]},rfl⟩⟩
  intro c
  simp [promote_iff, resideSpec, or_and_right, exists_or]

/-! ### Object of intention and corresponding unintended object

The ordering here concerns what one wants to reach through this very
action. It is indexed by the person who wants it. The queried reading
specifies whose perspective is at issue. We check that this is an actor.
A positive priority represents something intended, zero covers both
aversion and indifference. Multiple equally foremost goals are allowed.

For 50 an action can have an unintended object even when it has no
actual wanted object. Compare the result borne by this participant with
the normal result on a chief goal for this usage. An input paradigm
gives these reference readings independently of the actual preferences.
Result IDs distinguish types of action-result relation, e.g. contact
in touching and perception in seeing. Equal IDs mean the same manner
of connection. Reference readings must describe the same action type.
-/

structure Aim where
  target : Target
  owner : Nat
  priority : Nat → Scale

def wanted (a : Aim) :=
  (agents a.target.scene).contains a.owner &&
    offer a.target (leaders a.target (a.priority a.owner)) [[.karman]]

def wantedSpec (a : Aim) : Prop :=
  Principal a.target.scene a.owner ∧ Maximal a.target (a.priority a.owner) ∧
    a.target.names = [.karman]

private def planned : Aim := ⟨atTwo .karman,1,fun _ => id⟩

-- coverage: 1.4.49 | exactGoal | Assign karman to a foremost positive goal of the event's actor without inheriting a location condition.
-- reading: 1.4.49 | exactGoal | Kāśikā on kartur īpsitatamam contrasting the actor's intention with someone else's and subordinate aims | Actor dependencies, each person's ranking of intended attainments by this act and proposed target and label | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/04/
theorem exactGoal : RuleExact "1.4.49" wanted wantedSpec := by
  refine ⟨?_, ⟨planned,rfl⟩, ⟨{planned with owner := 2},rfl⟩⟩
  intro a
  simp [wanted, wantedSpec, ranked_iff, agents_iff]

structure Reference where
  things : List Nat
  priority : Scale
  results : List (Nat × Nat)

structure Unintended where
  act : Aim
  actual : List (Nat × Nat)
  usual : List Reference

def modes (r : Reference) :=
  (r.results.filter fun e => B015.prominent r.things r.priority e.1).map Prod.snd

def incidental (u : Unintended) : Bool :=
  let a := u.act
  let allowed := u.usual.flatMap modes
  let affected := (u.actual.filter fun e => allowed.contains e.2).map Prod.fst
  (agents a.target.scene).contains a.owner && a.priority a.owner a.target.x == 0 &&
    offer a.target affected [[.karman]]

def Parallel (u : Unintended) : Prop :=
  ∃ e, (u.act.target.x,e) ∈ u.actual ∧ ∃ r ∈ u.usual, ∃ y ∈ r.things,
    (y,e) ∈ r.results ∧ 0 < r.priority y ∧ ∀ z ∈ r.things, r.priority z ≤ r.priority y

def incidentalSpec (u : Unintended) : Prop :=
  let a := u.act
  Principal a.target.scene a.owner ∧ a.priority a.owner a.target.x = 0 ∧
    Parallel u ∧ Receives a.target .karman

theorem modes_iff (r : Reference) (e : Nat) :
    e ∈ modes r ↔ ∃ y ∈ r.things,
      (y,e) ∈ r.results ∧ 0 < r.priority y ∧ ∀ z ∈ r.things, r.priority z ≤ r.priority y := by
  simp [modes, List.mem_map, Prod.exists, B015.prominent, B015.peak_le, and_assoc,
    and_comm, and_left_comm]

private def unwanted : Unintended :=
  ⟨{planned with priority := fun _ _ => 0}, [(2,7)], [⟨[4,5],id,[(4,8),(5,7)]⟩]⟩

-- coverage: 1.4.50 | exactIncidental | An indifferent or disliked participant receives karman when affected in the same way as a maximally desired goal.
-- reading: 1.4.50 | exactIncidental | Kāśikā and Bālamanoramā on tathāyuktam taking the shared manner to be the action's result, even without a desired object in this event | Actual actor priorities and effect relations plus independently analyzed typical goal readings for the same action | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.50.htm
theorem exactIncidental : RuleExact "1.4.50" incidental incidentalSpec := by
  refine ⟨?_, ⟨unwanted,rfl⟩, ⟨{unwanted with actual := [(2,8)]}, rfl⟩⟩
  intro u
  simp [incidental, incidentalSpec, Parallel, Receives, offer_iff, List.mem_map,
    Prod.exists, List.mem_flatMap, modes_iff, agents_iff, and_assoc, and_left_comm, and_comm]

/-!
### Unspecified second object

Use the Kāśikā's explicit eight-entry parigaṇanā. The longer list in
the Laghusiddhāntakaumudī is a different reading. The first six entries
require the factor enabling the thing used or obtained. For brū and
śās the second participant is connected with the primary content.
These are distinct semantic relations, prior to grammatical designation.
A hand, a vessel or a source already specified by another kāraka
analysis cannot be reclassified as akathita by this test.
-/

inductive DoubleRoot where
  | duh | yac | rudh | prach | bhiks | ci | bru | sas | other
  deriving DecidableEq

inductive Bond where
  | enablesUse | associatedWithContent | other
  deriving DecidableEq

structure Connection where
  personOrThing : Nat
  kind : Bond
  theme : Nat

structure Double where
  target : Target
  root : DoubleRoot
  links : List Connection
  prior : List (Nat × Role)

def relationFor (r : DoubleRoot) : List Bond :=
  if [DoubleRoot.bru,.sas].contains r then [.associatedWithContent]
  else if r == .other then [] else [.enablesUse]

def secondObject (q : Double) :=
  let earlier := q.prior.map Prod.fst
  let linked := q.links.filter fun l =>
    (relationFor q.root).contains l.kind && q.target.scene.objects.contains l.theme &&
    l.personOrThing != l.theme && !earlier.contains l.personOrThing
  offer q.target (linked.map Connection.personOrThing) [[.karman]]

def Appropriate (r : DoubleRoot) (b : Bond) : Prop :=
  ((r = .duh ∨ r = .yac ∨ r = .rudh ∨ r = .prach ∨ r = .bhiks ∨ r = .ci) ∧
    b = .enablesUse) ∨ ((r = .bru ∨ r = .sas) ∧ b = .associatedWithContent)

theorem relation_iff (r : DoubleRoot) (b : Bond) :
    b ∈ relationFor r ↔ Appropriate r b := by
  cases r <;> simp [relationFor, Appropriate]

def secondSpec (q : Double) : Prop :=
  (∀ r, (q.target.x,r) ∉ q.prior) ∧
  (∃ l ∈ q.links, l.personOrThing = q.target.x ∧ l.theme ∈ q.target.scene.objects ∧
    l.personOrThing ≠ l.theme ∧ Appropriate q.root l.kind) ∧ Receives q.target .karman

private def milk : Double :=
  ⟨⟨{participants := [1,2,3], controls := [(1,2),(1,3)], objects := [3]},2,[.karman]⟩,
   .duh,[⟨2,.enablesUse,3⟩],[(1,.kartr),(3,.karman)]⟩

private theorem unassigned (p : List (Nat × Role)) (x : Nat) :
    (!((p.map Prod.fst).contains x)) ↔ ∀ r, (x,r) ∉ p := by
  simp [List.mem_map, Prod.exists]

-- coverage: 1.4.51 | exactSecondObject | Compute the additional karman from the two kinds of connection with a distinct primary object, excluding participants with prior specific names.
-- reading: 1.4.51 | exactSecondObject | Kāśikā's eight-entry enumeration of akathita, with the enabling relation for six roots and content association for brū and śās | Root, principal object occurrences, semantic links and the full record of earlier kāraka assignments for this event | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.51.htm
theorem exactSecondObject : RuleExact "1.4.51" secondObject secondSpec := by
  refine ⟨?_, ⟨milk,rfl⟩, ⟨{milk with prior := (2,.apadana) :: milk.prior},rfl⟩⟩
  intro q
  simp only [secondObject, offer_iff, List.mem_map, List.mem_filter, Bool.and_eq_true,
    List.contains_iff_mem, relation_iff, bne_iff_ne, unassigned,
    List.mem_singleton, secondSpec, Receives]
  constructor
  · rintro ⟨⟨l,⟨hl,⟨⟨⟨hr,ho⟩,hn⟩,h⟩⟩,he⟩,rec⟩
    rw [he] at h
    exact ⟨h,⟨l,hl,he,ho,hn,hr⟩,rec⟩
  · rintro ⟨h,⟨l,hl,he,ho,hn,hr⟩,rec⟩
    exact ⟨⟨l,⟨hl,⟨⟨⟨hr,ho⟩,hn⟩,he.symm ▸ h⟩⟩,he⟩,rec⟩

/-!
### Identity across a causative step

For 52 use the five classes and the negative qualifications in the
Kāśikā. The Bālamanoramā distinguishes the animal driver with vah,
harmful eating with bhakṣ, causal ṇic from class-forming ṇic, and
the underlying valency of the base from overt arguments. Its discussion
of buddhi motivates the general-knowledge reading. A merely particular
perception is distinct. Speech as object includes a text such as the
Veda. Producing speech need not mean having speech as an object.
Additional positive vārttika grants such as jalpati are separate rules.

The scene in the target is the state *before* adding the causal suffix.
The candidate ID is unchanged across the two stages. Causative depth
counts effective causative layers currently on the base, irrespective
of deletion in pronunciation. The lexical object frame is for the given
root sense. It includes implicit objects and excludes purely adjunct
measures of time or path. The role bundle proposed is at the new stage.

The later 53 is an override in both directions. As noted by Nyāsa,
some hṛ and kṛ uses would qualify under 52 and others would not. At this
local step we retain both choices for either root. The separate extension
to abhivād and dṛś under middle inflection is outside the sūtra grant.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/04/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.52.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.53.htm
-/

/-- ni is ṇīñ of conveying. The remaining keys distinguish vah of
conveying, ad, khād, bhakṣ, hṛ and kṛ from every other lexical entry. -/
inductive Base where
  | ni | vah | ad | khad | bhaks | hr | kr | other
  deriving DecidableEq, Repr

inductive Meaning where
  | movement | knowledge | ingestion | injury | other
  deriving DecidableEq, Repr

inductive Theme where
  | speech | other
  deriving DecidableEq, Repr

inductive Addition where
  | causative | classNi | other
  deriving DecidableEq, Repr

inductive Prompter where
  | animalDriver | other
  deriving DecidableEq, Repr

structure Shift where
  old : Target
  lexical : Base := .other
  meanings : List Meaning := []
  objects : List Theme := []
  prompter : Prompter := .other
  priorDepth : Nat := 0
  addition : Addition := .causative

def five (q : Shift) :=
  q.meanings.any (fun m => [Meaning.movement,.knowledge,.ingestion].contains m) ||
    q.objects.isEmpty || q.objects.contains .speech

def exceptions (q : Shift) : Bool :=
  match q.lexical with
  | .ni | .ad | .khad => true
  | .vah => q.prompter != .animalDriver
  | .bhaks => !q.meanings.contains .injury
  | _ => false

def moveAgent (q : Shift) (options : List (List Role)) :=
  match q.priorDepth, q.addition with
  | 0, .causative => offer q.old (agents q.old.scene) options
  | _, _ => false

def mandatory (q : Shift) :=
  if five q && !exceptions q then moveAgent q [[.karman]] else false

def optionalMove (q : Shift) :=
  if [Base.hr,.kr].contains q.lexical then moveAgent q [[.kartr],[.karman]] else false

def Fresh (q : Shift) : Prop :=
  q.addition = .causative ∧ q.priorDepth = 0 ∧ Principal q.old.scene q.old.x

def Classifies (q : Shift) : Prop :=
  Meaning.movement ∈ q.meanings ∨ Meaning.knowledge ∈ q.meanings ∨
  Meaning.ingestion ∈ q.meanings ∨ Theme.speech ∈ q.objects ∨ q.objects = []

def Unblocked (q : Shift) : Prop :=
  q.lexical ≠ .ni ∧ q.lexical ≠ .ad ∧ q.lexical ≠ .khad ∧
  (q.lexical = .vah → q.prompter = .animalDriver) ∧
  (q.lexical = .bhaks → Meaning.injury ∈ q.meanings)

def mandatorySpec (q : Shift) : Prop :=
  Fresh q ∧ Classifies q ∧ Unblocked q ∧ q.old.names = [.karman]

def optionalSpec (q : Shift) : Prop :=
  Fresh q ∧ (q.lexical = .hr ∨ q.lexical = .kr) ∧
    (q.old.names = [.karman] ∨ q.old.names = [.kartr])

theorem five_iff (q : Shift) : five q ↔ Classifies q := by
  simp [five, Classifies, List.any_eq_true, and_or_left, exists_or, or_assoc, or_comm, or_left_comm]

theorem unblocked_iff (q : Shift) : (!exceptions q) ↔ Unblocked q := by
  cases h : q.lexical <;> simp [Unblocked, exceptions, h]

theorem move_iff (q : Shift) (options : List (List Role)) :
    moveAgent q options ↔ Fresh q ∧ q.old.names ∈ options := by
  unfold moveAgent Fresh
  cases q.addition <;> cases q.priorDepth <;>
    simp [offer_iff, agents_iff, Principal, and_assoc, and_left_comm, and_comm]

private def caused (r : Role) : Shift := {old := ⟨pair,1,[r]⟩}

-- coverage: 1.4.52 | exactCausee | Assign karman to the original agent on entering the causative in the five classes, including the nī, vah, ad, khād and bhakṣ restrictions.
-- reading: 1.4.52 | exactCausee | Kāśikā's five classes with its negative qualifications and Bālamanoramā on the driver, harm and inherent valency, before 53 | Base entry and meanings, lexical objects, driver status, causative history, original actor dependencies and proposed labels | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.52.htm
theorem exactCausee : RuleExact "1.4.52" mandatory mandatorySpec := by
  refine ⟨?_,
    ⟨{caused .karman with lexical := .vah, objects := [.other], meanings := [.movement], prompter := .animalDriver},rfl⟩,
    ⟨{caused .karman with lexical := .vah, objects := [.other], meanings := [.movement]},rfl⟩⟩
  intro q
  simp [mandatory, mandatorySpec, five_iff, unblocked_iff, move_iff, and_assoc, and_comm,
    and_left_comm]
  intro _ _ _
  simpa using unblocked_iff q

-- coverage: 1.4.53 | exactHrKr | Give the original agent of hṛ or kṛ the choice of karman or retained kartṛ on first causativization, independently of membership in 52.
-- reading: 1.4.53 | exactHrKr | Nyāsa on hṛkror anyatarasyām admitting both attained and unattained cases, before the separate abhivādi and dṛś supplement | Lexical root, current causal depth, newly added suffix, pre-causative participants and proposed result | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.53.htm
theorem exactHrKr : RuleExact "1.4.53" optionalMove optionalSpec := by
  refine ⟨?_, ⟨{caused .kartr with lexical := .hr},rfl⟩,
    ⟨{caused .karman with lexical := .kr, priorDepth := 1},rfl⟩⟩
  intro q
  simp [optionalMove, optionalSpec, move_iff, and_assoc, and_comm, and_left_comm, or_comm]

example :
    mandatory {caused .karman with lexical := .bhaks, meanings := [.ingestion]} = false ∧
    mandatory {caused .karman with lexical := .bhaks, meanings := [.ingestion,.injury]} = true ∧
    mandatory {caused .karman with objects := [.speech]} = true ∧
    mandatory {caused .karman with addition := .classNi} = false ∧
    mandatory {caused .karman with objects := [.other]} = false := by decide

/-- An optional causee does not require 52 to have fired. Conversely,
retention is available even if 52 would have promoted the agent. -/
example :
    let transitive := {caused .karman with lexical := .kr, objects := [.other]}
    let moving := {caused .karman with lexical := .hr, meanings := [.movement]}
    mandatory transitive = false ∧ optionalMove transitive = true ∧
    mandatory moving = true ∧
    optionalMove {moving with old := {moving.old with names := [.kartr]}} = true := by decide

end Panini.Certified.Relations
