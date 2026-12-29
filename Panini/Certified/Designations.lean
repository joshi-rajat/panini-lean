import Panini.RuleExact
import Panini.Batch.B013
import Panini.Batch.B014
import Panini.Batch.B015

/-!
# Conflicting prescriptions and designation domains

This file uses the Kāśikā's later-in-text reading of 1.4.2 and
the Nyāsa's jāti interpretation of anyārthau. A prescription has
independent room if there is a context in its domain outside the
competitor's domain. Compare the worked examples and the distinction
between parā and anavakāśā in the commentaries on 1.4.1.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.1.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.2.htm

Upstream inputs are the proposals at the current stage and the
applicability domains of their rules, before these conflicts are
resolved. Context numbers identify cells of a **complete partition**
by applicability. Any finite collection of rules admits such a
partition, even on an infinite language. Multiplicity and order of
cells are immaterial. For example, for two rules on suffixes one
can use the four combinations of membership in the two suffix
classes. Missing a cell where just one rule applies would incorrectly
turn an ordinary overlap into an exception.

Rule numbers use the pinned order 10000a + 1000p + n. A site identifies
one slot of one grammatical object at a stage where the proposal is
visible. The effect is its complete new value. Thus writes to unrelated
slots, mutually invisible operations and proposals with identical effects
do not present an equal-strength conflict. Strings label arbitrary
grammatical data, including replacements, additions and deletions.
-/
namespace Panini.Certified.Designations

structure Site where
  token : Nat
  slot : Nat
  stage : Nat
  deriving DecidableEq, Repr

structure Proposal where
  number : Nat
  site : Site
  cells : List Nat
  value : List String
  deriving DecidableEq, Repr

def room (p r : Proposal) := p.cells.any fun i => !r.cells.contains i
def Room (p r : Proposal) := ∃ c ∈ p.cells, c ∉ r.cells

theorem room_iff (p r : Proposal) : room p r ↔ Room p r := by
  simp [room, Room, List.any_eq_true]

theorem contained_iff (p r : Proposal) :
    room p r = false ↔ ∀ c ∈ p.cells, c ∈ r.cells := by
  rw [← Bool.not_eq_true, room_iff]
  simp [Room]

/-!
### The equal-strength conflict of 1.4.2

The application data include the cells after the left or right
operation alone. A rule which still applies after its competitor
has the nitya advantage if the converse fails. Inner and outer
conditioning are relative to the pair and supplied by the grammatical
analysis. Other independent blocks and invisibility are assessed
upstream. The result is the one operation this rule selects now.
Whether another operation can be considered at a later stage is
independent. A negative answer neither cancels applicable exceptions
nor prevents ordinary applications outside a conflict.
-/
inductive Conditioning where
  | internal | external
  deriving DecidableEq

structure Conflict where
  current : Nat
  left : Proposal
  right : Proposal
  afterLeft : Nat
  afterRight : Nat
  leftContext : Conditioning
  rightContext : Conditioning
  proposed : Proposal

def simultaneous (q : Conflict) :=
  q.left.site == q.right.site && q.left.value != q.right.value &&
    q.left.cells.contains q.current && q.right.cells.contains q.current

def balanced (q : Conflict) :=
  room q.left q.right && room q.right q.left &&
    (q.left.cells.contains q.afterRight == q.right.cells.contains q.afterLeft) &&
    q.leftContext == q.rightContext

def settle (q : Conflict) : Option Proposal :=
  if simultaneous q && balanced q then
    if q.left.number < q.right.number then some q.right
    else if q.right.number < q.left.number then some q.left else none
  else none

def later (q : Conflict) := settle q == some q.proposed

def Clash (q : Conflict) : Prop :=
  q.left.site = q.right.site ∧ q.left.value ≠ q.right.value ∧
  q.current ∈ q.left.cells ∧ q.current ∈ q.right.cells

def EqualStrength (q : Conflict) : Prop :=
  Room q.left q.right ∧ Room q.right q.left ∧
    (q.afterRight ∈ q.left.cells ↔ q.afterLeft ∈ q.right.cells) ∧
    q.leftContext = q.rightContext

def LaterLaw (q : Conflict) : Prop :=
  Clash q ∧ EqualStrength q ∧
    ((q.proposed = q.left ∧ q.right.number < q.left.number) ∨
     (q.proposed = q.right ∧ q.left.number < q.right.number))

theorem balanced_iff (q : Conflict) : balanced q ↔ EqualStrength q := by
  have h : q.left.cells.contains q.afterRight = q.right.cells.contains q.afterLeft ↔
      (q.afterRight ∈ q.left.cells ↔ q.afterLeft ∈ q.right.cells) := by
    rw [Bool.eq_iff_iff]
    simp
  simp [balanced, room_iff, EqualStrength, and_assoc, h]

/-- The two analyses from 7.3.102 and 7.3.103 test the same final a.
Their independent cells are bhyām and su. At bhyas both apply.
The replacement of a by either ā or e removes both opportunities.
Cell 3 also covers any environment with neither condition. -/
private def spell (r : Nat) (cs : List Nat) (v : String) : Proposal :=
  ⟨r,⟨1,0,0⟩,cs,[v]⟩

private def longA := spell 73102 [0,1] "ā"
private def raised := spell 73103 [0,2] "e"
private def bhyas : Conflict :=
  ⟨0,longA,raised,3,3,.internal,.internal,raised⟩


-- coverage: 1.4.2 | exactLater | For simultaneous incompatible equal-strength prescriptions with independent scope, select exactly the later operation.
-- reading: 1.4.2 | exactLater | Kāśikā and Nyāsa on independent outlets and the traditional textual order, excluding exceptions and unequal nityatva or internality | Visible operations, rule positions, complete applicability cells, current and post-operation cells, relative conditioning and proposed operation | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.2.htm
theorem exactLater : RuleExact "1.4.2" later LaterLaw := by
  refine ⟨?_, ⟨bhyas,by decide⟩, ⟨{bhyas with proposed := longA},by decide⟩⟩
  intro q
  have h : simultaneous q ↔ Clash q := by simp [simultaneous, Clash, and_assoc]
  by_cases hl : q.left.number < q.right.number
  · have hn := Nat.not_lt.mpr (Nat.le_of_lt hl)
    simp [later, settle, hl, hn, h, balanced_iff, LaterLaw, eq_comm (a := q.proposed), and_assoc]
  · by_cases hr : q.right.number < q.left.number <;>
      simp [later, settle, hl, hr, h, balanced_iff, LaterLaw, eq_comm (a := q.proposed), and_assoc]

open Panini.Batch

/-- Independent lexical controls for the two outlet cells and overlap. -/
theorem controls :
    (B013.lengthening .instrDu).isSome = true ∧ B013.raising .instrDu = none ∧
    B013.lengthening .locPl = none ∧ (B013.raising .locPl).isSome = true ∧
    (B013.lengthening .datPl).isSome = true ∧ (B013.raising .datPl).isSome = true ∧
    (settle bhyas).map Proposal.value = some ["e"] ∧
    settle {bhyas with left := raised, right := longA} = some raised ∧
    settle {bhyas with current := 1} = none ∧
    settle {bhyas with current := 2} = none ∧
    settle {bhyas with afterLeft := 2} = none ∧
    settle {bhyas with leftContext := .external} = none := by decide

/-!
### A single designation, 1.4.1

One query concerns one derivational branch at one locus. Proposals
here are designation grants alone. In particular the heading creates
a conflict even when two names could coexist elsewhere. Optional
choices and explicitly authorized co-designations are properties
of the *input grants*. Thus a grant has one principal name plus any
fellow names licensed together by the individual rule or an independent
prescription for coexistence. No extra name can be introduced by the
resolver. Compare ca in 1.4.55, prāk in 1.4.56, and the Nyāsa's
vyavasthita-vibhāṣā explanation of aṅga together with pada or bha.

The heading starts after 1.4.1 and ends before 2.2.38. Other names
are untouched. For each rival with a different grant, an exception
with no independent outlet prevails, even when earlier. If both have
independent outlets the later wins. This is the designation comparison
of Bālamanoramā and Tattvabodhinī. The procedure needs no artificial
tie breaker. If the supplied analyses do not distinguish a winner,
no unique output is certified.
-/
structure Naming where
  subject : Site
  cell : Nat
  grants : List Proposal
  proposed : List String

def eligible (q : Naming) (p : Proposal) :=
  p.site == q.subject && (14001 < p.number && p.number < 22038) &&
    !p.value.isEmpty && p.cells.contains q.cell

def Eligible (q : Naming) (p : Proposal) :=
  p.site = q.subject ∧ 14001 < p.number ∧ p.number < 22038 ∧
    p.value ≠ [] ∧ q.cell ∈ p.cells

def pool (q : Naming) := q.grants.filter (eligible q)

def Active (q : Naming) (p : Proposal) := p ∈ q.grants ∧ Eligible q p

theorem pool_iff (q : Naming) (p : Proposal) : p ∈ pool q ↔ Active q p := by
  simp [pool, eligible, Active, Eligible, and_assoc]

def prevails (p r : Proposal) :=
  p.value == r.value || (room r p && (!room p r || r.number < p.number))

def StrictException (p r : Proposal) :=
  (∀ i ∈ p.cells, i ∈ r.cells) ∧ Room r p

def LaterName (p r : Proposal) :=
  Room p r ∧ Room r p ∧ r.number < p.number

theorem prevails_iff (p r : Proposal) :
    prevails p r ↔ (p.value ≠ r.value → StrictException p r ∨ LaterName p r) := by
  by_cases h : p.value = r.value
  · simp [prevails, h]
  · by_cases hp : room p r = true
    · have hn : ¬(∀ i ∈ p.cells, i ∈ r.cells) := by
        rw [← contained_iff, hp]
        decide
      simp [prevails, StrictException, LaterName, h, hp, hn, (room_iff p r).mp hp, room_iff]
    · have hc := (contained_iff p r).mp (by simpa using hp)
      simp [prevails, StrictException, LaterName, h, hp, hc, room_iff, ← room_iff p r]
      exact fun _ => hc

def survivors (q : Naming) :=
  ((pool q).filter fun p => (pool q).all (prevails p)).map Proposal.value

def single (q : Naming) := (survivors q).contains q.proposed

def OneLaw (q : Naming) : Prop :=
  ∃ p, Active q p ∧ p.value = q.proposed ∧
    ∀ r, Active q r → p.value ≠ r.value → StrictException p r ∨ LaterName p r

private def light := spell 14010 [0,1] "laghu"
private def heavy := spell 14011 [0] "guru"
private def cluster : Naming := ⟨light.site,0,[light,heavy],["guru"]⟩


-- coverage: 1.4.1 | exactSingle | At a designation locus after 1.4.1 and before 2.2.38 choose one grant by exception priority or later independent prescription.
-- reading: 1.4.1 | exactSingle | Kāśikā with Bālamanoramā and Tattvabodhinī on parā and anavakāśā, preserving expressly linked names as one grant | Visible name proposals on one branch with original rule positions, common designation slot, complete applicability cells and independently licensed co-names | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.1.htm
theorem exactSingle : RuleExact "1.4.1" single OneLaw := by
  refine ⟨?_, ⟨cluster,by decide⟩,
    ⟨{cluster with proposed := ["laghu","guru"]},by decide⟩⟩
  intro q
  simp only [single, survivors, List.contains_iff_mem, List.mem_map, List.mem_filter,
    pool_iff, List.all_eq_true, prevails_iff, OneLaw]
  constructor
  · rintro ⟨p,⟨h,u⟩,e⟩
    exact ⟨p,h,e,u⟩
  · rintro ⟨p,h,e,u⟩
    exact ⟨p,⟨h,u⟩,e⟩

/-- The resolver cannot certify different name results at one locus.
In particular, an earlier rule with no other opportunity blocks a
later general one independently of the order of the input list. -/
theorem uniqueName (q : Naming) (xs ys : List String)
    (hx : xs ∈ survivors q) (hy : ys ∈ survivors q) : xs = ys := by
  simp only [survivors, List.mem_map, List.mem_filter, List.all_eq_true] at hx hy
  obtain ⟨p,⟨hp,wp⟩,rfl⟩ := hx
  obtain ⟨r,⟨hr,wr⟩,rfl⟩ := hy
  by_cases e : p.value = r.value
  · exact e
  have f := wp r hr
  have g := wr p hp
  simp only [prevails, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true', decide_eq_true_eq, e, Ne.symm e, false_or] at f g
  rw [g.1] at f
  rw [f.1] at g
  simp at f g
  omega

/-- Independent scopes versus a true exception. The bow is a source
for the arrows and the instrument of piercing. Each rule has uses
elsewhere, so karaṇa prevails. In bhavadīya, pada before a sit affix
takes priority even over the later bha. See Tattvabodhinī on 1.4.1. -/
private def bow : Naming :=
  {cluster with
    grants := [spell 14042 [0,1] "karaṇa",spell 14024 [0,2] "apādāna"]
    proposed := ["karaṇa"]}

private def sit : Naming :=
  {cluster with
    grants := [spell 14016 [0] "pada",spell 14018 [0,1] "bha"]
    proposed := ["pada"]}

theorem differentGrounds :
    single bow = true ∧ single sit = true ∧
    single {bow with proposed := ["apādāna"]} = false ∧
    single {sit with proposed := ["bha"]} = false ∧
    single {cluster with cell := 1, proposed := ["laghu"]} = true ∧
    single {cluster with grants := [spell 22038 [0] "guru"]} = false ∧
    single {cluster with grants := [spell 14001 [0] "guru"]} = false := by decide


/-!
### Scope of the kāraka rules

A participant is given with its **semantic** dependencies. For each
participation link the head is either an action to whose realization
it contributes or a nominal it qualifies. The head distinction matters
in the Kāśikā's example of a falling leaf of a tree. A nominative or
any other case ending is unnecessary at this stage. The 1.4.23 heading
restricts the domain of 1.4.24–55. It does not choose one of their names.
-/
open B015 (Role)

inductive Head where
  | action (id : Nat)
  | noun (id : Nat)
  deriving DecidableEq

structure Focus where
  action : Nat
  links : List (Nat × Head)
  participant : Nat

def participants (f : Focus) :=
  (f.links.filter fun e => e.2 == .action f.action).map Prod.fst

def Contributes (f : Focus) (x : Nat) :=
  (x,Head.action f.action) ∈ f.links

theorem participates (f : Focus) (x : Nat) :
    x ∈ participants f ↔ Contributes f x := by
  simp [participants, Contributes, List.mem_map]

def domain (rule : Nat) (f : Focus) :=
  if 14023 < rule && rule < 14056 then participants f else []

def restrict (q : Nat × Focus) := (domain q.1 q.2).contains q.2.participant

def KarakaScope (q : Nat × Focus) :=
  14024 ≤ q.1 ∧ q.1 ≤ 14055 ∧ Contributes q.2 q.2.participant

theorem domain_iff (r : Nat) (f : Focus) (x : Nat) :
    x ∈ domain r f ↔ 14024 ≤ r ∧ r ≤ 14055 ∧ Contributes f x := by
  have h : (decide (14023 < r) && decide (r < 14056)) = true ↔
      14024 ≤ r ∧ r ≤ 14055 := by simp <;> omega
  simp [domain, h, apply_ite, participates, and_assoc]

private def leaf : Focus := ⟨0,[(1,.action 0),(2,.noun 1),(2,.action 3)],2⟩
private def scene : Focus := ⟨0,[(1,.action 0),(2,.action 0),(3,.action 0)],2⟩

-- coverage: 1.4.23 | exactDomain | Restrict the entire kāraka section to participants contributing to the action being analyzed.
-- reading: 1.4.23 | exactDomain | Kāśikā on kārake as a qualifying heading and nimitta of the action, excluding noun-only dependencies | Position of prospective rule, action identifier, participant and event-specific semantic links | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/04/
theorem exactDomain : RuleExact "1.4.23" restrict KarakaScope := by
  refine ⟨?_, ⟨(14024,scene),by decide⟩, ⟨(14024,leaf),by decide⟩⟩
  intro q
  simp [restrict, KarakaScope, domain_iff]

structure Target extends Focus where
  names : List Role

def confer (r : Nat) (t : Target) (xs : List Nat) (names : List Role) : Bool :=
  (xs.filter fun x => (domain r t.toFocus).contains x).contains t.participant &&
    names == t.names

def Gets (t : Target) (names : List Role) :=
  Contributes t.toFocus t.participant ∧ t.names = names

theorem confer_iff (r : Nat) (hr : 14024 ≤ r ∧ r ≤ 14055) (t : Target)
    (xs : List Nat) (ns : List Role) :
    confer r t xs ns ↔ t.participant ∈ xs ∧ Gets t ns := by
  simp [confer, domain_iff, hr.1, hr.2, Gets, and_assoc, eq_comm (a := ns)]

/-!
The Nyāsa makes dhruva relative to a particular separation. Contact
can be a connection construed by the speaker. No coordinate system,
stationary origin or overt motion word is required. Tracks distinguish
the two sides of the change. Each is oriented by the participant whose
departure is being described. The other end need not be motionless.
For two moving animals a separate track can record each one's movement.
-/
structure Track where
  action : Nat
  mover : Nat
  before : List Nat
  afterStage : List Nat

structure Separation extends Target where
  tracks : List Track

def lost (r : Track) :=
  r.before.filter fun x => x != r.mover && !r.afterStage.contains x

def detach (q : Separation) :=
  confer 14024 q.toTarget
    ((q.tracks.filter fun r => r.action == q.action).flatMap lost) [.apadana]

def Departure (q : Separation) : Prop :=
  (∃ t ∈ q.tracks, t.action = q.action ∧ q.participant ≠ t.mover ∧
    q.participant ∈ t.before ∧ q.participant ∉ t.afterStage) ∧
  Gets q.toTarget [.apadana]

private def horse : Separation :=
  ⟨⟨scene,[.apadana]⟩,[⟨0,1,[2,3],[3]⟩,⟨1,2,[1],[]⟩]⟩

-- coverage: 1.4.24 | exactDeparture | Assign apādāna to the other terminus of a connection lost in the departure under consideration, even if itself moving.
-- reading: 1.4.24 | exactDeparture | Kāśikā and Nyāsa on avadhi in separation, without separate supplements on disgust, abstention and carelessness | Participants, oriented changes of contact for each movement, action identifier and proposed designation | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.24.htm
theorem exactDeparture : RuleExact "1.4.24" detach Departure := by
  refine ⟨?_, ⟨horse,by decide⟩, ⟨{horse with participant := 3},by decide⟩⟩
  intro q
  rw [detach, confer_iff _ (by decide)]
  simp [Departure, List.mem_flatMap, lost, and_assoc, and_left_comm, and_comm]


/-!
### Prevention and instigation

Following Bālamanoramā on 1.4.27, īpsita concerns the *preventer's*
intention. This includes the barley one desires to protect even if
one does not own it. The term is positive and need not denote the
greatest desideratum. If the animal itself is wanted most in this
action the later 1.4.49 can supersede this local grant. The separately
analyzed interests refer only to what is sought through this action.
There is no prior contact requirement here.
-/
structure Intention where
  action : Nat
  actor : Nat
  sought : List Nat

structure Prevention extends Target where
  /-- The triples record an action of checking another's activity,
  its performer, and the one whose activity is checked. -/
  checks : List (Nat × Nat × Nat)
  interests : List Intention

def preventers (q : Prevention) :=
  (q.checks.filter fun t => t.1 == q.action).map fun t => t.2.1

def prevent (q : Prevention) :=
  let xs := q.interests.filter fun i =>
    i.action == q.action && (preventers q).contains i.actor
  confer 14027 q.toTarget (xs.flatMap Intention.sought) [.apadana]

def PreventLaw (q : Prevention) :=
  (∃ i ∈ q.interests, i.action = q.action ∧
    (∃ x, (q.action,i.actor,x) ∈ q.checks) ∧ q.participant ∈ i.sought) ∧
  Gets q.toTarget [.apadana]

theorem preventers_iff (q : Prevention) (a : Nat) :
    a ∈ preventers q ↔ ∃ x, (q.action,a,x) ∈ q.checks := by
  simp [preventers, List.mem_map, and_assoc]

private def barley : Prevention :=
  ⟨⟨scene,[.apadana]⟩,[(0,1,3)],[⟨0,1,[2]⟩,⟨0,3,[1]⟩]⟩

-- coverage: 1.4.27 | exactPrevent | Give apādāna to an intended participant with a verb of prevention before independent priority of the foremost object.
-- reading: 1.4.27 | exactPrevent | Bālamanoramā on what the preventer desires in this action, without requiring ownership or prior contact | Prevention events with agent and restrained participant, action-specific interests, semantic links and proposed names | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.27.htm
theorem exactPrevent : RuleExact "1.4.27" prevent PreventLaw := by
  refine ⟨?_, ⟨barley,by decide⟩, ⟨{barley with participant := 1},by decide⟩⟩
  intro q
  simp only [prevent, confer_iff 14027 (by decide)]
  simp [List.mem_flatMap, preventers_iff, PreventLaw, and_assoc]

/-- The simple action has its own participants and subordination
relations. An inducing factor may be a person giving directions or
a circumstance functioning as an inducement. The latter includes
the alms in the Nyāsa's example. The subject of the simple action
retains independence in that action even when prompted. -/
structure Prompt extends Target where
  simple : B015.Scene
  /-- Links from an instigator to the participant induced to act
  in the specified simple action. -/
  incentives : List (Nat × Nat)

def prompted (q : Prompt) :=
  (q.incentives.filter fun p =>
    B015.baseAgent q.simple p.2 == some .kartr).map Prod.fst

def instigate (q : Prompt) :=
  confer 14055 q.toTarget (prompted q) [.hetu,.kartr]

def CauseLaw (q : Prompt) :=
  (∃ x ∈ q.simple.participants, (q.participant,x) ∈ q.incentives ∧
    ∀ y, (y,x) ∉ q.simple.controls) ∧ Gets q.toTarget [.hetu,.kartr]

private def alms : Prompt :=
  ⟨⟨scene,[.hetu,.kartr]⟩,⟨[1,3],[(1,3)],[],[]⟩,[(2,1)]⟩

-- coverage: 1.4.55 | exactCause | An instigator of the independent actor receives both hetu and kartṛ in one grant.
-- reading: 1.4.55 | exactCause | Kāśikā and Nyāsa on the force of ca and both literal and figurative instigation | Simple event and controls, inducing relations to its participants, causative action links and proposed ordered bundle | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.55.htm
theorem exactCause : RuleExact "1.4.55" instigate CauseLaw := by
  refine ⟨?_, ⟨alms,by decide⟩, ⟨{alms with incentives := [(2,3)]},by decide⟩⟩
  intro q
  rw [instigate, confer_iff _ (by decide)]
  simp [prompted, List.mem_map, B015.independent_agent, CauseLaw, and_assoc, and_left_comm,
    and_comm]


/-!
### Particle status

The Kāśikā takes adhiriśvare as the limit. We test the direct
contribution before that sūtra (1.4.97 in the pinned division), not
before the later īśvare of 3.4.13. Some indexing, including the
pinned ad field for 97, carries the heading through the boundary.
The direct scope used here follows prāg etasmād avadheḥ. This does
not remove adhi's independent status as a prādi of 1.4.58.

Input occurrences are the terms *introduced* under the individual
prescriptions, with their reference and term token. A mere statement
of order (80–82) or a heading (83) introduces no term. Designations
here are sets. Adding nipāta cannot remove gati, upasarga or
karmapravacanīya. A term already marked is left marked.
-/
inductive ParticleName where
  | nipata | gati | upasarga | karmapravacaniya | other (id : Nat)
  deriving DecidableEq

structure Particle where
  token : Nat
  introductions : List (Nat × Nat)
  prior : List ParticleName
  proposed : List ParticleName

def introduced (q : Particle) :=
  (q.introductions.filter fun p =>
    (14057 ≤ p.1 && p.1 ≤ 14079) || (14084 ≤ p.1 && p.1 ≤ 14096)).map Prod.snd

def IntroducedHere (q : Particle) :=
  ∃ r, (r,q.token) ∈ q.introductions ∧ 14056 < r ∧ r < 14097 ∧
    r ∉ [14080,14081,14082,14083]

def inheritName (q : Particle) :=
  let ns := ParticleName.nipata :: q.prior
  (introduced q).contains q.token && ns.all q.proposed.contains && q.proposed.all ns.contains

def NipataLaw (q : Particle) :=
  IntroducedHere q ∧ ∀ n, n ∈ q.proposed ↔ n = ParticleName.nipata ∨ n ∈ q.prior

theorem introduced_iff (q : Particle) : q.token ∈ introduced q ↔ IntroducedHere q := by
  simp [introduced, List.mem_map, IntroducedHere, and_assoc]
  apply exists_congr
  intro i
  apply and_congr_right'
  omega

private def pairNames : Particle :=
  ⟨1,[(14059,1),(14060,1)],[.upasarga,.gati],[.gati,.nipata,.upasarga]⟩

-- coverage: 1.4.56 | exactParticle | Every term introduced under the particle heading before adhiriśvare gains nipāta while keeping all prior names.
-- reading: 1.4.56 | exactParticle | Kāśikā reading prāk as terminating before 1.4.97 and authorizing coexistence, with other sources of nipāta independent | Introductions as rule and token pairs, target token and complete old and proposed name sets | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/04/
theorem exactParticle : RuleExact "1.4.56" inheritName NipataLaw := by
  refine ⟨?_, ⟨pairNames,by decide⟩,
    ⟨{pairNames with proposed := [.nipata,.gati]},by decide⟩⟩
  intro q
  simp only [inheritName, NipataLaw, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    introduced_iff, List.mem_cons, and_assoc]
  apply and_congr_right'
  exact ⟨fun ⟨hl,hr⟩ i => ⟨hr i,hl i⟩,fun h => ⟨fun i => (h i).mpr,fun i => (h i).mp⟩⟩


/-!
### Optional gati

The lexical list uses the Puṣpā Kāśikā's readings locanā,
vikampane and ārdram. Some digital witnesses differ, e.g. locana
on the Sanskrit Documents page numbered 1.4.73. The latter page's
Nyāsa explains the change into a previously absent state and the
precedence of actual cvi under 1.4.61.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.73.htm

Inputs use gaṇa citation forms before external sandhi. On the gati
branch the five lavana-class terms have the irregular m ending
preserved under the special prescription. Other terms have ordinary
treatment. Nonapplication leaves inflection to its ordinary rules.
The inherited nipāta name is a separate step under 1.4.56.
-/
def plainTerms : List String :=
  ["sākṣāt","mithyā","cintā","bhadrā","locanā","vibhāṣā","saṃpatkā","āsthā",
   "amā","śraddhā","prājaryā","prājaruhā","vījaryā","vījaruhā","saṃsaryā","arthe",
   "agnau","vaśe","vikampane","vihasane","prahasane","pratapane","prādus","namas","āvis"]

def mTerms := ["lavaṇam","uṣṇam","śītam","udakam","ārdram"]

inductive GatiStep where
  | normal
  | gati (citation : String) (preserveM : Bool)
  deriving DecidableEq

structure Transition where
  word : String
  hasCvi : Bool
  verb : Nat
  /-- Root identities with marker, by verb token. -/
  roots : List (Nat × String)
  /-- Actions to which this word is linked as a result predicate. -/
  linked : List Nat
  /-- The denoted property of the affected object on either side
  of this action. -/
  initial : Bool
  finalState : Bool
  proposed : GatiStep

def changeSteps (q : Transition) : List GatiStep :=
  if q.hasCvi || q.initial || !q.finalState then []
  else if q.linked.contains q.verb && q.roots.contains (q.verb,"kṛñ") then
    if mTerms.contains q.word then [.normal,.gati q.word true]
    else if plainTerms.contains q.word then [.normal,.gati q.word false] else []
  else []

def change (q : Transition) := (changeSteps q).contains q.proposed

def ChangeLaw (q : Transition) :=
  q.verb ∈ q.linked ∧ (q.verb,"kṛñ") ∈ q.roots ∧
    q.initial = false ∧ q.finalState = true ∧ q.hasCvi = false ∧
    (q.word ∈ plainTerms ∨ q.word ∈ mTerms) ∧
    (q.proposed = .normal ∨ q.proposed = .gati q.word (decide (q.word ∈ mTerms)))

private def salt : Transition :=
  ⟨"lavaṇam",false,2,[(2,"kṛñ")],[2],false,true,.gati "lavaṇam" true⟩

-- coverage: 1.4.74 | exactChange | Give the sākṣāt group optional gati with kṛñ in a newly acquired state, preserving special m in the five specified gati forms.
-- reading: 1.4.74 | exactChange | Puṣpā Kāśikā gaṇa list and Nyāsa on cvi sense without an actual cvi suffix | Canonical gaṇa citation, cvi history, linked action and root, property before and after, proposed designation step | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/04/
theorem exactChange : RuleExact "1.4.74" change ChangeLaw := by
  refine ⟨?_, ⟨salt,by decide⟩, ⟨{salt with initial := true},by decide⟩⟩
  intro q
  by_cases h : q.word ∈ mTerms <;>
    simp [change, changeSteps, ChangeLaw, h, and_assoc, and_left_comm, and_comm]

example : change {salt with proposed := .normal} = true ∧
    change {salt with proposed := .gati "lavaṇam" false} = false ∧
    change {salt with hasCvi := true} = false ∧
    change {salt with word := "sākṣāt", proposed := .gati "sākṣāt" false} = true := by decide


/-!
### Vedic forms and an open gaṇa

The Nyāsa takes 1.4.20 to authorize the forms themselves (sādhutva).
A single unconditional label would give the wrong result for ṛkvat.
We therefore ask whether a particular stem is sanctioned under this
heading. The named forms are computed with the two phonological
operations of B014. The open ākṛtigaṇa requires external lexical
evidence for further members. The caller supplies its remaining
entries at the same stage, each indexed by the lexical analysis
of a formation and recording its canonical stem before inflection.
The theorem is relative to that lexicon. Neither corpus discovery
nor the phonological histories of further members are inferred.
Negative answers concern this special authorization only.
-/
inductive Analysis where
  | ayasMayat | rcMatup | further (key : String)
  deriving DecidableEq

structure VedicForm where
  chandas : Bool
  origin : Analysis
  stem : String
  furtherEntries : List (String × String)

def vedicStems (q : VedicForm) : List String :=
  if !q.chandas then []
  else match q.origin with
    | .ayasMayat => [B014.spell .ayasMaya .bha .bha]
    | .rcMatup => [B014.spell .rcVat .pada .bha]
    | .further k => (q.furtherEntries.filter fun p => p.1 == k).map Prod.snd

def sanction (q : VedicForm) := (vedicStems q).contains q.stem

def Sanctioned (q : VedicForm) :=
  q.chandas = true ∧
    ((q.origin = .ayasMayat ∧ q.stem = "ayasmaya") ∨
     (q.origin = .rcMatup ∧ q.stem = "ṛkvat") ∨
     ∃ key, q.origin = .further key ∧ (key,q.stem) ∈ q.furtherEntries)

-- coverage: 1.4.20 | exactSanction | Authorize the Vedic ayasmaya group as forms, computing the two named stems and looking up all further members of the open class.
-- reading: 1.4.20 | exactSanction | Kāśikā and Nyāsa on sādhutva including mixed pada and bha effects in ṛkvat | Register, lexical formation identity, proposed uninflected stem and the remaining ākṛtigaṇa supplied as lexical entries | https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.4.20.htm
theorem exactSanction : RuleExact "1.4.20" sanction Sanctioned := by
  refine ⟨?_, ⟨⟨true,.rcMatup,"ṛkvat",[]⟩,by decide⟩,
    ⟨⟨false,.ayasMayat,"ayasmaya",[]⟩,by decide⟩⟩
  have ha : B014.spell .ayasMaya .bha .bha = "ayasmaya" := by decide
  have hr : B014.spell .rcVat .pada .bha = "ṛkvat" := by decide
  rintro ⟨c,t,s,lex⟩
  cases c <;> cases t <;>
    simp [sanction, vedicStems, Sanctioned, List.mem_map, ha, hr]

theorem mixedOnly (es : List (String × String)) (early late : B014.Status) :
    sanction ⟨true,.rcMatup,B014.spell .rcVat early late,es⟩ ↔
      early = .pada ∧ late = .bha := by
  rw [exactSanction.iff_spec]
  simp [Sanctioned, (B014.vedicReadings true early late).2.2]


/-!
### The two comparisons agree where both have authority

Scope and name formation are separate steps. Whenever two live
designation grants in scope both have independent outlets and equal
strength, the choice of 1.4.2 is precisely the designation which
survives the comparison of 1.4.1. In particular this comparison
cannot justify rejecting the earlier sit exception by textual order.
-/
theorem agree (q : Conflict) (n : Naming) (hc : Clash q) (he : EqualStrength q)
    (hl : Eligible n q.left) (hr : Eligible n q.right)
    (pair : n.grants = [q.left,q.right]) :
    q.right.value ∈ survivors n ↔ settle q = some q.right := by
  have hne := hc.2.1
  have hnr : q.left ≠ q.right := fun h => hne (congrArg Proposal.value h)
  have simultaneousNow : simultaneous q = true := by
    simp [simultaneous,hc.1,hne,hc.2.2.1,hc.2.2.2]
  have eligibleLeft : eligible n q.left = true := by
    simpa [Eligible, eligible, and_assoc] using hl
  have eligibleRight : eligible n q.right = true := by
    simpa [Eligible, eligible, and_assoc] using hr
  have thePool : pool n = [q.left,q.right] := by
    simp [pool, pair, eligibleLeft, eligibleRight]
  have le := (room_iff _ _).mpr he.1
  have re := (room_iff _ _).mpr he.2.1
  by_cases lt : q.left.number < q.right.number <;>
    by_cases gt : q.right.number < q.left.number <;>
    simp [survivors, thePool, List.mem_map, prevails, hne, Ne.symm hne, hnr,
      le, re, settle, simultaneousNow, (balanced_iff _).mpr he, lt, gt]

/-- The ca in 1.4.55 authorizes the pair together. Choosing just a
subset of this grant cannot be justified by ekasaṃjñā. -/
def promptNames (q : Prompt) (ns : List String) : Naming :=
  let grant : Proposal := ⟨14055,⟨q.participant,0,q.action⟩,[0],["hetu","kartṛ"]⟩
  ⟨grant.site,0,if instigate q then [grant] else [],ns⟩

theorem pairedNames (q : Prompt) (ns : List String) :
    single (promptNames q ns) ↔ CauseLaw q ∧ ns = ["hetu","kartṛ"] := by
  rw [← exactCause.iff_spec]
  cases h : instigate q <;>
    simp [single, survivors, pool, promptNames, h, eligible, prevails]


end Panini.Certified.Designations
