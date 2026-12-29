import Panini.Derivation.VerbalStem
import Panini.Batch.B017

/-!
# Agent endings in the preverb rules of 1.3.20–30

Inputs are analysed ordinary uses with one effective preverb at most.
As in B009 the left context is scanned outwards from the root. An
understood object is still an object. A case on a dependent of a
karmapravacanīya is not by itself evidence for an object of the root.
We distinguish one direct object and any number of instruments. In
particular an owner is identified by reference, not by grammatical case.

The selected commentary additions are the exclusion for a rattling
cart, the own-limb extension of tap, yam and han, and the additional
upa-sthā readings. We take lipsā in the transitive example without a
mantra instrument. The independent test still fires first, so a mantra
or absence of a karman cannot create a new parasmaipada option. For dā
we take the non-beneficiary reading, restricted to literal mouths in
the opening exception. We do not conflate it with dāṇ in 1.3.55.
The ordinary ā-yam branch without an object is expressly distinguished
from the transitive case in the Kāśikā on 1.3.75. Other transitive yam
inputs include the marriage construction of 1.3.56. We exclude bare
intransitive sam/ud-yam from applications and do not treat other
beneficiary rules except on hve and the selected yam uses.

No reciprocal actions, special affixes, san, ṇic, karmakartṛ, Vedic
options or independent competing grants. The compiler tests the stated
conditions on supplied uses. It does not decide whether all combinations
are idiomatic. The inflection section realizes only selected thematic
present stems and follows VerbalStem before word-final edits.

Kāśikā on 1.3.20–31, 56, 72, 75, 77 and 78
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.20.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.25.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.28.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.75.htm
-/

namespace Panini.Derivation.VoiceContext
open Batch Grammar.Personal
open B009 (Left Preverb)
open B012 (Pada Fruit)

inductive Object where
  | mouth (owner : Nat)
  | limb (owner : Nat)
  | spouse (marryingParty : Nat)
  | text | mantra | other
  deriving DecidableEq, Repr

def Object.entity : Object → B009.Entity
  | .mouth whom => .mouth whom
  | .mantra => .mantra
  | _ => .other

def Object.owner : Object → Option Nat
  | .mouth whom | .limb whom => some whom
  | _ => none

structure Context where
  actor : Party
  associate : Option B018.Associate := none
  left : List Left := []
  patient : Option Object := none
  instruments : List B009.Entity := []
  benefit : Fruit := .other

def Context.pre (q : Context) := B009.preverb q.left

def Context.args (q : Context) : List B009.Argument :=
  q.patient.toList.map (fun x => .karman x.entity) ++ q.instruments.map .karana

def Context.own (q : Context) := q.patient.bind Object.owner == some q.actor.id

theorem object_iff (q : Context) (x : B009.Entity) :
    B009.Argument.karman x ∈ q.args ↔ ∃ p, q.patient = some p ∧ p.entity = x := by
  simp [Context.args]

theorem instrument_iff (q : Context) (x : B009.Entity) :
    B009.Argument.karana x ∈ q.args ↔ x ∈ q.instruments := by
  simp [Context.args]

theorem intransitive (q : Context) :
    B009.akarmaka q.args = true ↔ q.patient = none := by
  rw [B009.akarmaka_iff]
  simp only [object_iff]
  cases he : q.patient with
  | none => simp
  | some p =>
    simp only [Option.some.injEq, exists_eq_left]
    exact iff_of_false (fun h => h p.entity ⟨p, rfl, rfl⟩) (by simp)

theorem owner_iff (q : Context) :
    q.own = true ↔ q.patient = some (.mouth q.actor.id) ∨
      q.patient = some (.limb q.actor.id) := by
  unfold Context.own
  cases h : q.patient with
  | none => simp
  | some p => cases p <;> simp [Object.owner]

inductive Standing where
  | ordinary | intention | arbiter | effort | rise | revenue
  | worship | contact | friendship | path | desire
  deriving DecidableEq, Repr

def Standing.sense : Standing → B009.Sense
  | .intention => .revealIntent
  | .arbiter => .takeAsArbiter
  | .effort => .strive
  | .rise => .rise
  | .revenue => .ariseAsRevenue
  | _ => .ordinary

/-- The longer sam series of the project, independent ṛcch and both
ṛ roots. Only the knowledge sense of vid belongs to the list. -/
inductive Series where
  | gam | rcch | prach | svar | rBhva | rJuhoty | shru | vidKnow
  deriving DecidableEq, Repr

def Series.root : Series → B009.Root
  | .gam => .gam | .rcch => .rcch | .prach => .prach | .svar => .svar
  | .rBhva => .rBhva | .rJuhoty => .rJuhoty | .shru => .shru | .vidKnow => .vidKnow

inductive Use where
  | da (opening : Bool)
  | krid (rattle : Bool)
  | stha (sense : Standing)
  | tap | yam | han | samGroup (member : Series)
  | hve (rivalry : Bool)
  deriving DecidableEq, Repr

def Use.root : Use → B009.Root
  | .da _ => .daGive | .krid _ => .krid | .stha _ => .stha
  | .tap => .tap | .yam => .yam | .han => .han
  | .samGroup x => x.root | .hve _ => .hve

def frame (q : Context) (u : Use) : B009.Frame :=
  { left := q.left, actor := q.actor.id, args := q.args
    sense := match u with
      | .da true => .opening | .stha s => s.sense | _ => .ordinary
    rivalry := match u with | .hve b => b | _ => false }

def early (q : Context) (u : Use) := B009.lexical u.root (frame q u)

/-- Use the same site-specific grant in each of the nine positions. -/
theorem early_iff (q : Context) (u : Use) (a : Agreement) :
    early q u = true ↔
    B009.plain u.root (frame q u) (grantSlot a) = some (B009.ending (grantSlot a)) := by
  simp [early, B009.plain_iff, B009.lexical, B009.akarmaka_iff]

/-- Read only the common prefix alternation relevant for 1.3.75.
All other particles are outside its licensing set. -/
def particle75 : Option Preverb → B012.Preverb
  | some .sam => .sam | some .ud => .ud | some .aa => .aa | _ => .bare

def topic : Object → B012.Topic
  | .text => .grantha
  | _ => .ordinary

def marriage (q : Context) (party : Nat) : B011.Frame :=
  { actor := q.actor.id
    modifiers := if q.pre = some .upa then [.upasarga .upa] else []
    sense := .marriage party }

def laterYam (q : Context) : List Pada :=
  match q.patient with
  | none => [.parasmai]
  | some obj =>
    let self : Bool := match obj with
      | .spouse party => B011.choose .yam (marriage q party) (.finite .lat) == .atmane
      | _ => false
    if self = true then [.atmane]
    else B012.choices (.simple (.yam (topic obj)) (particle75 q.pre)) q.benefit

def extraStanding : List Standing := [.worship, .contact, .friendship, .path]

/-- Supplement the B009 grants before taking any residual branch.
For an object registered as a body part, the owner is the same agent
used both in agreement and the marriage test. -/
def fallback (q : Context) : Use → List Pada
  | .stha sense =>
    if q.pre = some .upa ∧ sense ∈ extraStanding then [.atmane]
    else if q.pre = some .upa ∧ sense = .desire then [.parasmai, .atmane]
    else [.parasmai]
  | .tap =>
    if q.own ∧ q.pre ∈ [some .ud, some .vi] then [.atmane] else [.parasmai]
  | .yam => if q.own ∧ q.pre = some .aa then [.atmane] else laterYam q
  | .han => if q.own ∧ q.pre = some .aa then [.atmane] else [.parasmai]
  | .hve _ => B012.byFruit q.benefit
  | _ => [.parasmai]

def padas (q : Context) (u : Use) : List Pada :=
  if u = .krid true ∧ q.pre = some .sam then [.parasmai]
  else if early q u then [.atmane]
  else fallback q u


private def sg : Agreement := ⟨.prathama, .eka⟩

private theorem mouth (q : Context) :
    B009.Argument.karman (.mouth q.actor.id) ∈ q.args ↔
      q.patient = some (.mouth q.actor.id) := by
  rw [object_iff]
  constructor
  · rintro ⟨p, he, hp⟩
    cases p <;> simp [Object.entity] at hp
    rwa [hp] at he
  · exact fun h => ⟨_, h, rfl⟩

-- coverage: 1.3.20 | opening | The literal opening exclusion needs a mouth as direct object and identity of the owner with the actual actor.
theorem opening (q : Context) (op : Bool) :
    padas q (.da op) =
      if q.pre = some .aa ∧ ¬ (op ∧ q.patient = some (.mouth q.actor.id))
      then [.atmane] else [.parasmai] := by
  have he : early q (.da op) = true ↔
      q.pre = some .aa ∧ ¬ (op ∧ q.patient = some (.mouth q.actor.id)) := by
    rw [early_iff q _ sg, Use.root, B009.da_opening]
    cases op <;> simp [frame, mouth, Context.pre]
  simp only [padas, reduceCtorEq, false_and, if_false, he, fallback]

-- coverage: 1.3.21 | play | Keep āṅ with the three stated preverbs. Apply the cart-sound restriction only to sam.
theorem play (q : Context) (sound : Bool) :
    padas q (.krid sound) =
      if (q.pre = some .anu ∨ q.pre = some .sam ∨ q.pre = some .pari ∨
          q.pre = some .aa) ∧ ¬ (sound ∧ q.pre = some .sam)
      then [.atmane] else [.parasmai] := by
  simp only [padas, early_iff q _ sg, Use.root, B009.krid_play, Use.krid.injEq,
    fallback, frame, Context.pre]
  split <;> simp_all

/-- A more distant preverb cannot be recovered through a relational
anu. For this input the B017 optional case adhi is impossible. -/
def anuReadings (q : Context) (n : Nat) (f : B017.Frame) :
    List (Option B017.Case × List Pada) :=
  (B017.analyses .anu f (some .upasarga)).map fun a =>
    let left := match a with
      | .kp _ => Left.karmapravacaniya .anu
      | _ => .upasarga .anu
    let dep := match a with | .kp c => c | _ => none
    (dep, padas {q with left := List.replicate n .augment ++ left :: q.left} (.krid false))

private theorem skip (q : Context) (n : Nat) (x : Left) :
    ({q with left := List.replicate n .augment ++ x :: q.left} : Context).pre =
      B009.preverb (x :: q.left) := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [Context.pre, List.replicate_succ, List.cons_append,
      B009.preverb] using ih

-- coverage: 1.3.21 | anu_exact | Relational anu never triggers the play middle even behind augments or in front of another apparent preverb.
-- connects: Panini.Batch.B017 | Panini.Batch.B009 | anu_exact | The same semantic test determines both the relation of the dependent and whether anu reaches the lexical voice rule.
theorem anu_exact (q : Context) (n : Nat) (f : B017.Frame) :
    anuReadings q n f =
      if B017.Particle.anu ∈ B017.candidates f then
        [(B017.dependent f, [.parasmai])] else [(none, [.atmane])] := by
  unfold anuReadings B017.analyses
  split
  · rename_i h
    have he : f ≠ .authority .beforeKr := by
      intro eq
      rw [eq] at h
      exact (by decide : B017.Particle.anu ∉ B017.candidates (.authority .beforeKr)) h
    simp [he, play, skip, B009.preverb]
  · simp [play, skip, B009.preverb]

-- coverage: 1.4.86 | comparison | At the exact change of rank anu loses its accusative dependent and becomes available as the supplied verbal particle.
theorem comparison (q : Context) (n a b : Nat) :
    anuReadings q n (.rank a b) =
      if a < b then [(some .accusative, [.parasmai])] else [(none, [.atmane])] := by
  rw [anu_exact]
  by_cases h : a < b <;> simp [B017.candidates, B017.dependent, h]

-- coverage: 1.3.22 | standing | The four unconditional prefixes for sthā remain independent of transitivity and of any mantra.
-- coverage: 1.3.23 | standing | Only disclosure of intention and acceptance of an arbiter give a bare middle in the selected senses.
-- coverage: 1.3.24 | standing | With ud, striving alone suffices. Ordinary rising and accrual of revenue are both excluded.
theorem standing (q : Context) (s : Standing) (h : q.pre ≠ some .upa) :
    padas q (.stha s) =
      if q.pre ∈ [some .sam, some .ava, some .pra, some .vi] ∨
        (q.pre = none ∧ (s = .intention ∨ s = .arbiter)) ∨
        (q.pre = some .ud ∧ s = .effort) then [.atmane] else [.parasmai] := by
  have he : early q (.stha s) = true ↔
      q.pre ∈ [some .sam, some .ava, some .pra, some .vi] ∨
      (q.pre = none ∧ (s = .intention ∨ s = .arbiter)) ∨
      (q.pre = some .ud ∧ s = .effort) := by
    cases s <;> simp [early, B009.lexical, B009.independent, B009.conditioned_iff,
      B009.samSeries, frame, Use.root, Standing.sense, (show B009.preverb q.left = q.pre from rfl), h, or_assoc]
  simp only [padas, reduceCtorEq, false_and, if_false, he, fallback, h]

-- coverage: 1.3.25 | approach | Upasthā with an instrument mantra is obligatory middle and does not gain a second ending from the optional lipsā supplement.
-- coverage: 1.3.26 | approach | Absence of an object suffices with upa. In a transitive use without mantra distinguish the four additional fixed readings and optional lipsā.
theorem approach (q : Context) (s : Standing) (h : q.pre = some .upa) :
    padas q (.stha s) =
      if .mantra ∈ q.instruments ∨ q.patient = none ∨ s ∈ extraStanding then [.atmane]
      else if s = .desire then [.parasmai, .atmane] else [.parasmai] := by
  have he : early q (.stha s) = true ↔ .mantra ∈ q.instruments ∨ q.patient = none := by
    rw [early_iff q _ sg, Use.root, B009.upa_stha (frame q (.stha s)) _ h, ← B009.akarmaka_iff]
    simp only [frame, instrument_iff, intransitive]
  simp only [padas, reduceCtorEq, false_and, if_false, he, fallback, h, true_and]
  split <;> rename_i he'
  · rcases he' with hi | hp
    · simp [hi]
    · simp [hp]
  · simp [not_or] at he'
    simp [he'.1, he'.2]


/-! ## Where intransitivity is inherited, supplemented, and dropped -/

private theorem no_object (q : Context) :
    (∀ x, B009.Argument.karman x ∉ q.args) ↔ q.patient = none :=
  (B009.akarmaka_iff q.args).symm.trans (intransitive q)

private theorem tap_early (q : Context) :
    early q .tap = true ↔ q.patient = none ∧ (q.pre = some .ud ∨ q.pre = some .vi) := by
  rw [early_iff q _ sg, Use.root, B009.tap_iff]
  simp only [frame, no_object, Context.pre]

private theorem two_early (q : Context) (u : Use) (hu : u = .yam ∨ u = .han) :
    early q u = true ↔ q.patient = none ∧ q.pre = some .aa := by
  rw [early_iff q _ sg, B009.yam_han _ (by rcases hu with rfl | rfl <;> simp [Use.root])]
  simp only [frame, no_object, Context.pre]

-- coverage: 1.3.27 | heat | Ud and vi with tap inherit the absence-of-object condition, extended here by the Kāśikā to an object that is the actor's own limb.
theorem heat (q : Context) :
    padas q .tap =
      if (q.pre = some .ud ∨ q.pre = some .vi) ∧ (q.patient = none ∨ q.own) then
        [.atmane] else [.parasmai] := by
  simp only [padas, tap_early, fallback, List.mem_cons, List.not_mem_nil, or_false,
    reduceCtorEq, false_and, if_false]
  by_cases hp : q.pre = some .ud ∨ q.pre = some .vi
  · by_cases ho : q.patient = none <;> simp [hp, ho]
  · simp [hp]

-- coverage: 1.3.28 | strike | With ā-han use the own-limb extension, excluding an object belonging to someone else.
theorem strike (q : Context) :
    padas q .han =
      if q.pre = some .aa ∧ (q.patient = none ∨ q.own) then [.atmane] else [.parasmai] := by
  simp only [padas, two_early q .han (.inr rfl), fallback, reduceCtorEq, false_and, if_false]
  by_cases hp : q.pre = some .aa <;> by_cases ho : q.patient = none <;> simp [hp, ho]

-- coverage: 1.3.28 | restrain | Ā-yam shares ā-han's early trigger before its own later grants are tested.
theorem restrain (q : Context) :
    padas q .yam =
      if q.pre = some .aa ∧ (q.patient = none ∨ q.own) then [.atmane] else laterYam q := by
  simp only [padas, two_early q .yam (.inl rfl), fallback, reduceCtorEq, false_and, if_false]
  by_cases hp : q.pre = some .aa <;> by_cases ho : q.patient = none <;> simp [hp, ho]

-- coverage: 1.3.20 | opposite | Reassigning the same mouth reverses the contrast between opening with ā-dā and striking with ā-han.
-- coverage: 1.3.28 | opposite | In the own-limb supplement the owner condition on ā-han has the opposite polarity from ā-dā.
theorem opposite (q : Context) (hp : q.pre = some .aa)
    (owner : Nat) (ho : q.patient = some (.mouth owner)) :
    (padas q (.da true), padas q .han) =
      if owner = q.actor.id then ([.parasmai], [.atmane]) else ([.atmane], [.parasmai]) := by
  rw [opening, strike]
  by_cases h : owner = q.actor.id <;> simp [owner_iff, hp, ho, h]

private theorem marriage_iff (q : Context) (party : Nat) :
    B011.choose .yam (marriage q party) (.finite .lat) = .atmane ↔
      q.pre = some .upa ∧ party = q.actor.id := by
  have h := B011.upa_yam_iff (marriage q party) .lat party
  by_cases hp : q.pre = some .upa <;> simpa [marriage, hp, B011.Frame.preverbs] using h

-- coverage: 1.3.56 | marriage_own | Upayama checks the same actor as ownership and the agreement controller, requiring that very party to marry.
-- connects: Panini.Batch.B009 | Panini.Batch.B011 | marriage_own | The transitive marriage reading is independent of the āṅ grant. Changing the beneficiary cannot repair a mismatch in the marrying party.
theorem marriage_own (q : Context) (hp : q.pre = some .upa)
    (party : Nat) (ho : q.patient = some (.spouse party)) :
    padas q .yam = if party = q.actor.id then [.atmane] else [.parasmai] := by
  rw [restrain]
  simp [hp, laterYam, ho, marriage_iff, B012.yamTopic, particle75]

private theorem transitive (q : Context) (p : Object) (ho : q.patient = some p)
    (h : q.pre ≠ some .upa) :
    laterYam q =
      if p ≠ .text ∧ (q.pre = some .sam ∨ q.pre = some .ud ∨ q.pre = some .aa) then
        B012.byFruit q.benefit else [.parasmai] := by
  cases p <;> simp [laterYam, ho, B012.yamTopic, topic, marriage_iff, h]
  all_goals
    cases hp : q.pre with
    | none => rfl
    | some x => cases x <;> rfl

-- coverage: 1.3.75 | yam_priority | The text exclusion and principal result condition affect transitive sam, ud and āṅ uses. The early āṅ grant takes precedence.
-- coverage: 1.3.77 | yam_priority | A linked expression of self-benefit gives two options only through the benefit-sensitive branch.
-- connects: Panini.Batch.B009 | Panini.Batch.B012 | yam_priority | Resolve the specific unrestricted-beneficiary ā-yam middle before considering the later grant on ordinary objects.
theorem yam_priority (q : Context) (p : Object) (ho : q.patient = some p)
    (hp : q.pre = some .sam ∨ q.pre = some .ud ∨ q.pre = some .aa) :
    padas q .yam =
      if q.pre = some .aa ∧ q.own then [.atmane]
      else if p = .text then [.parasmai] else B012.byFruit q.benefit := by
  have h : q.pre ≠ some .upa := by rcases hp with e | e | e <;> simp [e]
  rw [restrain, transitive q p ho h]
  by_cases e : p = .text <;> simp [ho, hp, e]

-- coverage: 1.3.29 | together | Exactly intransitive sam uses of the eight specified roots select the middle, even with an independent instrument.
theorem together (q : Context) (x : Series) :
    padas q (.samGroup x) =
      if q.patient = none ∧ q.pre = some .sam then [.atmane] else [.parasmai] := by
  have hx : x.root ∈ B009.samSeries := by cases x <;> decide
  simp only [padas, reduceCtorEq, false_and, if_false, early_iff q _ sg, Use.root,
    B009.sam_iff _ hx, frame, no_object, Context.pre, fallback]

-- coverage: 1.3.30 | call | Ni, sam, upa and vi give a middle even for another's benefit and even with a direct object.
-- coverage: 1.3.31 | call | With āṅ an actual challenge overrides the ordinary hve benefit test.
-- connects: Panini.Batch.B009 | Panini.Batch.B012 | call | The lexical hve grant takes priority over the potentially two-valued beneficiary route.
theorem call (q : Context) (rivalry : Bool) :
    padas q (.hve rivalry) =
      if q.pre = some .ni ∨ q.pre = some .sam ∨ q.pre = some .upa ∨
        q.pre = some .vi ∨ (q.pre = some .aa ∧ rivalry) then [.atmane]
      else B012.byFruit q.benefit := by
  simp only [padas, reduceCtorEq, false_and, if_false, early_iff q _ sg, Use.root,
    B009.hve_iff, frame, Context.pre, fallback]


/-! ## From a grant to an actual ending

Use the given thematic allomorphs, including the already adjusted
preverb junctions illustrated under the corresponding Kāśikā rules.
Here the varying part begins at the final thematic a. This display
does not attempt to spell the athematic present of dā or han. -/

def front : Use → Option Preverb → Option String
  | .krid _, none => some "krīḍ"
  | .krid _, some .anu => some "anukrīḍ"
  | .krid _, some .sam => some "saṃkrīḍ"
  | .krid _, some .pari => some "parikrīḍ"
  | .krid _, some .aa => some "ākrīḍ"
  | .stha _, none => some "tiṣṭh"
  | .stha _, some .sam => some "santiṣṭh"
  | .stha _, some .ava => some "avatiṣṭh"
  | .stha _, some .pra => some "pratiṣṭh"
  | .stha _, some .vi => some "vitiṣṭh"
  | .stha _, some .ud => some "uttiṣṭh"
  | .stha _, some .upa => some "upatiṣṭh"
  | .tap, some .ud => some "uttap"
  | .tap, some .vi => some "vitap"
  | .yam, some .aa => some "āyacch"
  | .yam, some .sam => some "saṃyacch"
  | .yam, some .ud => some "udyacch"
  | .yam, some .upa => some "upayacch"
  | .samGroup .gam, some .sam => some "saṃgacch"
  | .samGroup .prach, some .sam => some "saṃpṛcch"
  | .hve _, some .ni => some "nihvay"
  | .hve _, some .sam => some "saṃhvay"
  | .hve _, some .upa => some "upahvay"
  | .hve _, some .vi => some "vihvay"
  | .hve _, some .aa => some "āhvay"
  | _, _ => none

def endings (m : Mood) (q : Context) (u : Use) : List Material :=
  match controller q.actor q.associate with
  | none => []
  | some a => (padas q u).map fun d => realize m a (from12 d)

def forms (m : Mood) (q : Context) (u : Use) : List String :=
  match front u q.pre with
  | none => []
  | some s => (endings m q u).map fun e => s ++ VerbalStem.boundary e

private def Shape (l : List Pada) : Prop :=
  l = [.atmane] ∨ l = [.parasmai] ∨ l = [.parasmai, .atmane]

private theorem byFruit_shape (f : Fruit) : Shape (B012.byFruit f) := by
  cases f <;> simp [Shape, B012.byFruit]

private theorem later_shape (q : Context) : Shape (laterYam q) := by
  unfold laterYam
  split
  · exact .inr (.inl rfl)
  · simp only [B012.yamTopic]
    repeat' split
    all_goals first | exact byFruit_shape _ | simp [Shape]

private theorem shape (q : Context) (u : Use) : Shape (padas q u) := by
  unfold padas
  split
  · exact .inr (.inl rfl)
  split
  · exact .inl rfl
  cases u with
  | hve _ => exact byFruit_shape _
  | yam =>
    simp only [fallback]
    split
    · exact .inl rfl
    · exact later_shape _
  | _ => simp only [fallback] <;> (repeat' split) <;> simp [Shape]

-- connects: Panini.Grammar.Personal | Panini.Derivation.VerbalStem | forms_eq | Apply the thematic boundary procedure to the selected tiṅ material at the actual count and pronoun-controlled agreement.
theorem forms_eq (m : Mood) (q : Context) (u : Use) (s : String) (a : Agreement)
    (hs : front u q.pre = some s) (ha : controller q.actor q.associate = some a) :
    forms m q u =
      (padas q u).map fun d => s ++ VerbalStem.expected m a (from12 d) := by
  simp [forms, hs, endings, ha, List.map_map, Function.comp_def,
    (VerbalStem.boundary_grid m a _).2.2]

private theorem form_eq (m : Mood) (s : String) (a : Agreement) (x y : Pada) :
    s ++ VerbalStem.expected m a (from12 x) = s ++ VerbalStem.expected m a (from12 y) ↔
      x = y := by
  constructor
  · intro h
    have he := congrArg String.data h
    simp only [String.data_append] at he
    have eq := congrArg String.mk (List.append_cancel_left he)
    change VerbalStem.expected m a (from12 x) = VerbalStem.expected m a (from12 y) at eq
    obtain ⟨i, j⟩ := a
    revert eq
    cases m <;> cases i <;> cases j <;> cases x <;> cases y <;> decide
  · exact fun h => h ▸ rfl

theorem form_iff (m : Mood) (q : Context) (u : Use) (s : String)
    (a : Agreement) (d : Pada) (hs : front u q.pre = some s)
    (ha : controller q.actor q.associate = some a) :
    s ++ VerbalStem.expected m a (from12 d) ∈ forms m q u ↔ d ∈ padas q u := by
  rw [forms_eq m q u s a hs ha]
  simp [form_eq]

theorem no_collision (m : Mood) (q : Context) (u : Use) : (forms m q u).Nodup := by
  cases hs : front u q.pre with
  | none => simp [forms, hs]
  | some s =>
    cases ha : controller q.actor q.associate with
    | none => simp [forms, hs, endings, ha]
    | some a =>
      rw [forms_eq m q u s a hs ha]
      rcases shape q u with e | e | e <;> simp [e, form_eq]

theorem output_length (m : Mood) (q : Context) (u : Use) :
    (forms m q u).length =
      if q.actor.count = 0 ∨ front u q.pre = none then 0 else (padas q u).length := by
  simp only [← controller_missing q.actor q.associate]
  cases hs : front u q.pre <;> cases ha : controller q.actor q.associate <;>
    simp [forms, hs, endings, ha]

theorem rejected (m : Mood) (q : Context) (u : Use) :
    forms m q u = [] ↔ q.actor.count = 0 ∨ front u q.pre = none := by
  rw [← List.length_eq_zero_iff, output_length]
  rcases shape q u with e | e | e <;> split <;> simp_all

-- coverage: 1.3.75 | two_yam | The two forms of ā-yam require an object other than text or the agent's own limb and a separately signalled benefit to the agent.
-- connects: Panini.Batch.B012 | Panini.Derivation.VerbalStem | two_yam | Both optional padas give audible alternatives in either mood. The āṅ intransitive grant prevents a second form.
theorem two_yam (m : Mood) (q : Context) (h : q.pre = some .aa) :
    (forms m q .yam).length = 2 ↔ q.actor.count ≠ 0 ∧
      q.patient ≠ none ∧ q.patient ≠ some .text ∧ q.own = false ∧ q.benefit = .byWord := by
  rw [output_length]
  have hf : front .yam q.pre ≠ none := by rw [h]; decide
  by_cases hn : q.actor.count = 0
  · simp [hn]
  cases hp : q.patient with
  | none => simp [hn, hf, restrain, h, hp, front]
  | some p =>
    rw [yam_priority q p hp (.inr (.inr h))]
    by_cases ht : p = .text <;> cases he : q.own <;> cases hb : q.benefit <;>
      simp [hf, h, hn, ht, B012.byFruit, front]


-- coverage: 1.3.25 | two_stha | Both upatiṣṭh forms coexist exactly in the optional desire branch after the mantra and intransitive grants fail.
-- connects: Panini.Batch.B009 | Panini.Derivation.VerbalStem | two_stha | Infer the absence of a mantra instrument and the presence of an object from an observable pair of forms.
theorem two_stha (m : Mood) (q : Context) (s : Standing) (h : q.pre = some .upa) :
    (forms m q (.stha s)).length = 2 ↔
      q.actor.count ≠ 0 ∧ .mantra ∉ q.instruments ∧ q.patient ≠ none ∧ s = .desire := by
  rw [output_length, approach q s h]
  by_cases hn : q.actor.count = 0
  · simp [hn]
  by_cases hi : .mantra ∈ q.instruments
  · simp [hi, hn, h, front]
  by_cases hp : q.patient = none
  · simp [hi, hn, hp, h, front]
  cases s <;> simp [hi, hn, hp, h, front, extraStanding]

-- coverage: 1.3.29 | sam_contrast | The middle form of sam-gam discloses intransitivity at any known agreement slot.
-- coverage: 1.3.30 | sam_contrast | The corresponding form of sam-hve survives with or without an object.
-- connects: Panini.Batch.B009 | Panini.Grammar.Personal | sam_contrast | The single prefix sam and same controller give different tests at the two actual thematic boundaries.
theorem sam_contrast (m : Mood) (q : Context) (h : q.pre = some .sam)
    (a : Agreement) (ha : controller q.actor q.associate = some a) :
    let ending := VerbalStem.expected m a (from12 .atmane)
    ("saṃgacch" ++ ending ∈ forms m q (.samGroup .gam) ↔ q.patient = none) ∧
    "saṃhvay" ++ ending ∈ forms m q (.hve false) := by
  dsimp only
  rw [form_iff m q (.samGroup .gam) "saṃgacch" a .atmane (by rw [h]; rfl) ha,
      form_iff m q (.hve false) "saṃhvay" a .atmane (by rw [h]; rfl) ha, together, call]
  by_cases hp : q.patient = none <;> simp [hp, h]

-- connects: Panini.Batch.B018 | Panini.Batch.B011 | marriage_agreement | For an overt or implicit second person, the same agent must license the marriage sense and control the suffix.
theorem marriage_agreement (i j : Nat) (k : B018.Realization) (f : Fruit) :
    let q : Context :=
      { actor := ⟨i, 1⟩, associate := some ⟨.yusmad, i, k⟩
        left := [.upasarga .upa], patient := some (.spouse j), benefit := f }
    forms .lat q .yam = if j = i then ["upayacchase"] else ["upayacchasi"] := by
  intro q
  have hc : controller q.actor q.associate = some ⟨.madhyama, .eka⟩ := by
    rw [controller_iff]
    simp [q, B018.agree, CountFits]
  rw [forms_eq .lat q .yam "upayacch" _ rfl hc, marriage_own q rfl j rfl]
  by_cases h : j = i <;> simp only [q, h, if_true, if_false]
  <;> rfl

private def test (pre : Preverb) : Context :=
  { actor := ⟨3, 1⟩, left := [.upasarga pre] }

theorem stance_controls :
    let q := test .upa
    forms .lat {q with patient := some .mantra} (.stha .ordinary) = ["upatiṣṭhati"] ∧
    forms .lat {q with patient := some .other, instruments := [.mantra]} (.stha .ordinary) =
      ["upatiṣṭhate"] ∧
    forms .lat {q with patient := some .other} (.stha .desire) =
      ["upatiṣṭhati", "upatiṣṭhate"] ∧
    forms .lat (test .ud) (.stha .effort) = ["uttiṣṭhate"] ∧
    forms .lat (test .ud) (.stha .revenue) = ["uttiṣṭhati"] ∧
    forms .lat (test .sam) (.krid true) = ["saṃkrīḍati"] ∧
    forms .lat (test .sam) (.krid false) = ["saṃkrīḍate"] := by decide

theorem body_controls :
    let q := test .aa
    forms .lat {q with actor := ⟨3, 2⟩} .yam = ["āyacchete"] ∧
    forms .lat {q with actor := ⟨3, 4⟩} .yam = ["āyacchante"] ∧
    forms .lat {q with patient := some (.limb 3)} .yam = ["āyacchate"] ∧
    forms .lat {q with patient := some (.limb 5)} .yam = ["āyacchati"] ∧
    forms .lot {q with patient := some .other, benefit := .byWord} .yam =
      ["āyacchatu", "āyacchatām"] ∧
    forms .lat {(test .ud) with patient := some .text, benefit := .agent} .yam =
      ["udyacchati"] ∧
    forms .lat {(test .ud) with patient := some (.limb 3)} .tap = ["uttapate"] ∧
    forms .lat {(test .ud) with patient := some (.limb 4)} .tap = ["uttapati"] ∧
    forms .lat {q with actor := ⟨3, 0⟩} .yam = [] := by decide

end Panini.Derivation.VoiceContext
