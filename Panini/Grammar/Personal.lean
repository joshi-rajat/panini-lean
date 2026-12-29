import Panini.Batch.B009
import Panini.Batch.B010
import Panini.Batch.B011
import Panini.Batch.B012
import Panini.Batch.B014
import Panini.Batch.B018
import Panini.Batch.B061
import Panini.Batch.B062

/-!
# From a role and a principal result to personal endings

Ordinary laṭ and loṭ, with three local agent analyses. We use kram in
the senses of B010, unprefixed pac with its principal beneficiary, and
upa-ram with or without a direct object. No competing lexical conditions
are assumed. The same object controls transitivity, availability of the
patient reading, and agreement in that reading. An unspoken object counts.
The process reading is impersonal, third singular. The controller has at
most one relevant pronoun, which may be understood. Counts use the ordinary
numerical reading. Zero is rejected for the selected controller.

Input supplies a licensed lexical use, argument analysis and participant
identities, a requested role, the pronoun analysis and the lakāra. In pac,
explicitSelf means another linked word expresses agent benefit, as opposed
to merely intending that benefit. The preverb and sense labels of B010
are conditional on applicability to kram. The program cannot establish
lexical plausibility or attestations from those labels. No karmakartṛ,
coordinated agreement, quotation, derived stems or Vedic choices.

Outputs are intermediate endings with evidence. We retain jh, hi and
the separate ā augment at this stage. No stem allomorphy, later sound
changes or complete word forms are asserted.

Sources, in addition to the documentation of the imported fragments
* Kāśikā 1.3.13, 38–43, 72, 77–78 and 84–85
  https://sa.wikisource.org/wiki/काशिका/प्रथमोऽध्यायः/तृतीयः_पादः
* Bālamanoramā 1.3.84–85 for the two valencies of upa-ram
  https://ashtadhyayi.com/balamanorama/61
* On 3.4.69 and the pronoun as controller
  https://ashtadhyayi.com/laghukaumudi/12
  https://sanskritlibrary.org/syntaxParis/papers/cardonaDer.pdf
* On assignment of tiṅ, ṭi replacement and loṭ
  https://www.learnsanskrit.org/vyakarana/tinanta/tin-siddhi/
  https://ashtadhyayi.github.io/suutra/3.4/
-/

namespace Panini.Grammar.Personal

open Panini.Batch
open Panini.Batch.B018 (Pada Person Vacana Associate)

inductive Mood where
  | lat | lot
  deriving DecidableEq, Repr

structure Party where
  id : Nat
  count : Nat
  deriving DecidableEq, Repr

inductive Benefit where
  | intended (who : Nat)
  | explicitSelf
  deriving DecidableEq, Repr

inductive Verb where
  | kram (pre : B010.Preverbs) (sense : B010.KramSense)
  | pac (benefit : Benefit)
  | upaRam
  deriving DecidableEq, Repr

structure Request where
  verb : Verb
  agent : Party
  patient : Option Party := none
  associate : Option Associate := none
  role : B061.Role := .agent
  deriving Repr

def root : Verb → String
  | .kram .. => "kram" | .pac _ => "pac" | .upaRam => "ram"

def useOf (q : Request) : B061.Use :=
  {root := root q.verb, objectId := q.patient.map Party.id}

structure Agreement where
  person : Person
  number : Vacana
  deriving DecidableEq, Repr

def number (n : Nat) : Option Vacana := B014.select (.eka, .dvi, .bahu) n

def controller (x : Party) (a : Option Associate) : Option Agreement :=
  (number x.count).map fun v => ⟨B018.agree x.id a, v⟩

def CountFits (n : Nat) : Vacana → Prop
  | .eka => n = 1
  | .dvi => n = 2
  | .bahu => 3 ≤ n

-- connects: Panini.Batch.B014 | Panini.Batch.B018 | controller_iff | Ordinary numerical columns and reference-sensitive agreement jointly identify the selected slot.
-- coverage: 1.4.21 | controller_iff | A counted controller uses the plural column exactly from three upward.
-- coverage: 1.4.22 | controller_iff | One and two select singular and dual, with zero excluded.
theorem controller_iff (x : Party) (a : Option Associate) (h : Person) (v : Vacana) :
    controller x a = some ⟨h, v⟩ ↔ h = B018.agree x.id a ∧ CountFits x.count v := by
  have criterion : number x.count = some v ↔ CountFits x.count v := by
    unfold number B014.select
    cases v <;> simp only [CountFits, ← (B014.smallerColumns x.count).2,
      ← (B014.smallerColumns x.count).1, ← B014.pluralColumn]
    all_goals cases B014.column x.count with
      | none => decide
      | some n => cases n <;> decide
  rw [← criterion, controller]
  cases number x.count <;> simp [eq_comm]

theorem controller_missing (x : Party) (a : Option Associate) :
    controller x a = none ↔ x.count = 0 := by
  rcases x with ⟨i,n⟩
  match n with
  | 0 | 1 | 2 | _ + 3 => simp [controller, number, B014.select, B014.column]

def grantSlot (a : Agreement) : B009.Slot :=
  ⟨match a.person with
    | .prathama => .prathama | .madhyama => .madhyama | .uttama => .uttama,
   match a.number with
    | .eka => .singular | .dvi => .dual | .bahu => .plural⟩

/-- Keep the underlying grant in non-agent uses. For pac keep the ordinary
decision *before* considering the linked word. -/
inductive Evidence where
  | nonAgent (grant : B009.Ending)
  | stride (decision : B010.Choice)
  | cooking (ordinary : B011.Pada) (explicitSelf : Bool)
  | cessation (valency : B012.Valency)

def from10 : B010.Pada → Pada
  | .atmanepada => .atmane | .parasmaipada => .parasmai

def from12 : B012.Pada → Pada
  | .atmane => .atmane | .parasmai => .parasmai

def Evidence.padas : Evidence → List Pada
  | .nonAgent _ => [.atmane]
  | .stride d => d.padas.map from10
  | .cooking d shown =>
    let f := if d = .atmane then
      (if shown then B012.Fruit.byWord else .agent) else .other
    (B012.select .agent (.simple .pac .bare) f).map from12
  | .cessation v => (B012.select .agent (.simple (.ram v) .upa) .other).map from12

def agentEvidence (m : Mood) (q : Request) : Evidence :=
  match q.verb with
  | .kram p s =>
    let args := if q.patient.isSome then [B010.Argument.object .other] else []
    .stride (B010.select (.kram s) ⟨q.agent.id, p, args⟩)
  | .pac benefit =>
    let who := match benefit with
      | .intended x => x | .explicitSelf => q.agent.id
    let frame : B011.Frame := { actor := q.agent.id, beneficiary := who }
    let env := if m == .lat then B011.Lakara.lat else .lot
    .cooking (B011.choose .pac frame (.finite env)) (benefit == .explicitSelf)
  | .upaRam => .cessation (if q.patient.isSome then .transitive else .intransitive)

structure Plan where
  agreement : Agreement
  evidence : Evidence

/-- The role test precedes agreement. B009.offer has no root restriction
for a licensed patient or process reading, hence its generic root here. -/
def plan (m : Mood) (q : Request) : Option Plan := do
  guard (q.role ∈ B061.readings (useOf q) .lakara)
  match q.role with
  | .agent => return ⟨← controller q.agent q.associate, agentEvidence m q⟩
  | .object =>
    let x ← q.patient
    let a ← controller x q.associate
    let e ← B009.offer .other {} (.karman (grantSlot a))
    return ⟨a, .nonAgent e⟩
  | .process =>
    let e ← B009.offer .other {} .bhava
    return ⟨⟨.prathama, .eka⟩, .nonAgent e⟩
  | _ => none

/-! ## The three representations of a personal ending -/

def to61 : Pada → B061.Pada
  | .parasmai => .parasmai | .atmane => .atmane

def slot : Agreement → B061.Slot
  | ⟨.prathama, .eka⟩ => .praSg | ⟨.prathama, .dvi⟩ => .praDu
  | ⟨.prathama, .bahu⟩ => .praPl
  | ⟨.madhyama, .eka⟩ => .madSg | ⟨.madhyama, .dvi⟩ => .madDu
  | ⟨.madhyama, .bahu⟩ => .madPl
  | ⟨.uttama, .eka⟩ => .uttSg | ⟨.uttama, .dvi⟩ => .uttDu
  | ⟨.uttama, .bahu⟩ => .uttPl

def token (m : Mood) (a : Agreement) (d : Pada) : B061.Token :=
  B061.assign (to61 d) (slot a) (.la (if m == .lat then .lat else .lot))

def to62 : Pada → B062.Pada
  | .parasmai => .para | .atmane => .atma

def person62 : Person → B062.Person
  | .prathama => .prathama | .madhyama => .madhyama | .uttama => .uttama

def number62 : Vacana → B062.Number
  | .eka => .sg | .dvi => .du | .bahu => .pl

def sound : B062.Sound → String
  | .a => "a" | .aa => "ā" | .i => "i" | .ii => "ī" | .u => "u"
  | .e => "e" | .ai => "ai" | .t => "t" | .th => "th" | .dh => "dh"
  | .jh => "jh" | .s => "s" | .n => "n" | .m => "m" | .v => "v"
  | .h => "h" | .r => "r" | .y => "y"

def spell (xs : B062.Sounds) : String := String.join (xs.map sound)

-- connects: Panini.Batch.B018 | Panini.Batch.B061 | assignment | Every selected index names the marked affix assigned at that exact slot.
-- connects: Panini.Batch.B061 | Panini.Batch.B062 | assignment | Removing the explicit marker fields of the assigned affix recovers the raw sound sequence in all eighteen positions.
-- coverage: 3.4.77 | assignment | Tagged laṭ and loṭ undergo assignment preserving the selected mood.
-- coverage: 3.4.78 | assignment | All eighteen marked affix citations and their marker-free texts agree across the inventories.
theorem assignment (m : Mood) (a : Agreement) (d : Pada) :
    token m a d = .ting (if m == .lat then .lat else .lot) (to61 d) (slot a) ∧
    (token m a d).affix.map B061.Ending.citation =
      some (B018.tingNames.get (B018.selectTing d a.person a.number)) ∧
    (token m a d).affix.map B061.Ending.text =
      some (spell (B062.raw (to62 d) (person62 a.person) (number62 a.number))) := by
  rcases a with ⟨h,n⟩
  cases h <;> cases n <;> cases d <;> exact ⟨rfl, rfl, rfl⟩

def present (a : Agreement) : Pada → B061.Ending
  | .parasmai => B061.basic .parasmai (slot a)
  | .atmane => B061.middle .lat (slot a)

-- connects: Panini.Batch.B061 | Panini.Batch.B062 | present_middle | The ṭi scan and the sound-based e substitution agree on ordinary laṭ, including thās.
-- coverage: 3.4.79 | present_middle | The ordinary laṭ middle endings have the expected e replacement across all nine slots.
-- coverage: 3.4.80 | present_middle | The second singular middle has se, which is unique in this series.
theorem present_middle (a : Agreement) :
    (present a .atmane).text = spell (B062.middleE (person62 a.person) (number62 a.number)) ∧
    ((present a .atmane).text = "se" ↔ a = ⟨.madhyama, .eka⟩) := by
  rcases a with ⟨h,n⟩
  cases h <;> cases n <;> decide

theorem present_refinement (q : Request) (a : Agreement) (d : Pada) :
    B061.refineToken (.ordinary (root q.verb)) (token .lat a d) =
      [(root q.verb, present a d)] := by
  cases d <;> rfl

structure Material where
  augment : String
  ending : String
  pit : Bool
  deriving DecidableEq, Repr

def realize (m : Mood) (a : Agreement) (d : Pada) : Material :=
  match m with
  | .lat => ⟨"", (present a d).text, (present a d).pit⟩
  | .lot =>
    let i := B062.imperative .ordinary (to62 d) (person62 a.person) (number62 a.number)
    ⟨spell i.augment, spell i.body, i.pit⟩

structure Result where
  evidence : Evidence
  index : B018.Ting
  assigned : B061.Token
  material : Material

def finish (m : Mood) (p : Plan) (d : Pada) : Result :=
  let a := p.agreement
  ⟨p.evidence, B018.selectTing d a.person a.number, token m a d, realize m a d⟩

def derive (m : Mood) (q : Request) : List Result :=
  match plan m q with
  | none => []
  | some p => p.evidence.padas.map (finish m p)

def texts (m : Mood) (q : Request) : List String :=
  (derive m q).map fun x => x.material.augment ++ x.material.ending

/-- Every result has an explicit witness of both selection stages, and
every licensed branch occurs. No deduplication or fallback occurs here. -/
theorem mem_derive (m : Mood) (q : Request) (x : Result) :
    x ∈ derive m q ↔ ∃ p, plan m q = some p ∧
      ∃ d ∈ p.evidence.padas, finish m p d = x := by
  unfold derive
  cases plan m q <;> simp

-- connects: Panini.Batch.B018 | Panini.Batch.B061 | agreement | Decoding each generated ending recovers its licensed series, person and number alongside the correct citation.
-- coverage: 1.4.100 | agreement | The selected second-series tiṅ is recognized on each licensed middle branch.
-- coverage: 1.4.101 | agreement | Decoding the underlying verbal position recovers the chosen person.
-- coverage: 1.4.102 | agreement | The computed count column survives either pada choice.
theorem agreement {m : Mood} {q : Request} {x : Result} (hx : x ∈ derive m q) :
    ∃ p, plan m q = some p ∧ B018.padaAt x.index ∈ p.evidence.padas ∧
      B018.personAt x.index = p.agreement.person ∧
      B018.numberAt x.index.val = p.agreement.number ∧
      x.assigned.affix.map B061.Ending.citation = some (B018.tingNames.get x.index) := by
  obtain ⟨p, hp, d, hd, rfl⟩ := (mem_derive m q x).mp hx
  have back (h : Person) (v : Vacana) : B018.padaAt (B018.selectTing d h v) = d := by
    cases d <;> cases h <;> cases v <;> decide
  exact ⟨p, hp, by simpa only [finish, back] using hd, B018.personTriplets ..,
    B018.verbalColumns .., (assignment m p.agreement d).2.1⟩

/-! ## Exact domain, and when the two series survive -/

def imperson : Agreement := ⟨.prathama, .eka⟩

def middlePlan (a : Agreement) : Plan :=
  ⟨a, .nonAgent (B009.ending (grantSlot a))⟩

-- connects: Panini.Batch.B061 | Panini.Batch.B009 | plan_eq | Only a transitive patient or an intransitive process receives the non-agent grant.
-- connects: Panini.Batch.B009 | Panini.Batch.B018 | plan_eq | The granted patient ending uses the patient's own agreement, while bhāva fixes third singular.
-- coverage: 3.4.69 | plan_eq | Characterizes the role gate for a single analysed object or none.
-- coverage: 1.3.13 | plan_eq | Both admitted non-agent readings receive taṄ, before either lexical agent option.
theorem plan_eq (m : Mood) (q : Request) :
    plan m q = match q.role with
      | .agent => (controller q.agent q.associate).map fun a => ⟨a, agentEvidence m q⟩
      | .object => q.patient.bind fun x => (controller x q.associate).map middlePlan
      | .process => if q.patient.isSome then none else some (middlePlan imperson)
      | _ => none := by
  rcases q with ⟨v, x, o, a, r⟩
  cases r <;> cases o <;>
    simp [plan, guard, B061.lakaraReadings, useOf, B009.offer, middlePlan, imperson, grantSlot]
  all_goals generalize controller _ a = result
  all_goals cases result <;> rfl

def Supported (q : Request) : Prop :=
  match q.role with
  | .agent => q.agent.count ≠ 0
  | .object => ∃ x, q.patient = some x ∧ x.count ≠ 0
  | .process => q.patient = none
  | _ => False

theorem plan_missing (m : Mood) (q : Request) : plan m q = none ↔ ¬Supported q := by
  rw [plan_eq, Supported]
  cases q.role <;> cases q.patient <;> simp [controller_missing]

/-- The taṄ recorded in the evidence can itself be decoded. This checks
that the slot supplied to 1.3.13 survives the subsequent tiṅ assignment. -/
-- connects: Panini.Batch.B009 | Panini.Batch.B018 | grant_consistent | Decoding the stored non-agent grant agrees with decoding the independently assigned index.
theorem grant_consistent {m : Mood} {q : Request} {x : Result} {e : B009.Ending}
    (hx : x ∈ derive m q) (he : x.evidence = .nonAgent e) :
    B018.padaAt x.index = .atmane ∧
    e.slot = grantSlot ⟨B018.personAt x.index, B018.numberAt x.index.val⟩ := by
  obtain ⟨p, hp, d, hd, rfl⟩ := (mem_derive m q x).mp hx
  change p.evidence = .nonAgent e at he
  rw [he] at hd
  have hd' : d = .atmane := by simpa [Evidence.padas] using hd
  subst d
  have middle (h : Person) (n : Vacana) :
      B018.padaAt (B018.selectTing .atmane h n) = .atmane := by
    cases h <;> cases n <;> decide
  simp only [finish, middle, B018.personTriplets, B018.verbalColumns, true_and]
  apply (B009.ending_iff _ _).mp
  rw [plan_eq] at hp
  cases hr : q.role <;> simp [hr] at hp
  · obtain ⟨_, _, rfl⟩ := hp
    simp only [agentEvidence] at he
    split at he <;> contradiction
  · cases ho : q.patient <;> simp [ho] at hp
    obtain ⟨_, _, rfl⟩ := hp
    exact Evidence.nonAgent.inj he
  · rw [← hp.2] at he ⊢
    exact Evidence.nonAgent.inj he

-- connects: Panini.Batch.B011 | Panini.Batch.B012 | cooking_choices | Ordinary principal-beneficiary selection becomes optional for pac only with a separate linked signal.
-- coverage: 1.3.72 | cooking_choices | Unprefixed pac compares the principal beneficiary with the agent's identity.
-- coverage: 1.3.77 | cooking_choices | A word signalling agent benefit adds the parasmai branch while retaining the middle.
theorem cooking_choices (m : Mood) (q : Request) (b : Benefit) (h : q.verb = .pac b) :
    (agentEvidence m q).padas =
      match b with
      | .intended who => [if who = q.agent.id then .atmane else .parasmai]
      | .explicitSelf => [.parasmai, .atmane] := by
  cases b with
  | intended who =>
    by_cases he : who = q.agent.id <;>
      simp [agentEvidence, h, B011.choose, B011.licensed, B011.base, B011.localGround,
        B011.forAgent, B011.mark, he] <;> rfl
  | explicitSelf =>
    simp [agentEvidence, h, B011.choose, B011.licensed, B011.base, B011.localGround,
      B011.forAgent, B011.mark] <;> rfl

def OptionalAgent (q : Request) : Prop :=
  match q.verb with
  | .kram p s => p = .bare ∧ s ≠ .unimpeded ∧ s ≠ .zeal ∧ s ≠ .expansion
  | .pac b => b = .explicitSelf
  | .upaRam => q.patient = none

-- connects: Panini.Batch.B010 | Panini.Batch.B012 | agent_two_iff | Bare kram, explicit agent benefit with pac and intransitive upa-ram yield different option tests.
-- coverage: 1.3.43 | agent_two_iff | Bare kram branches outside the three obligatory senses of 1.3.38.
-- coverage: 1.3.85 | agent_two_iff | An unspoken object blocks the upa-ram option just as an overt one does.
theorem agent_two_iff (m : Mood) (q : Request) :
    (agentEvidence m q).padas.length = 2 ↔ OptionalAgent q := by
  unfold OptionalAgent
  cases h : q.verb with
  | kram p s =>
    have two (d : B010.Choice) :
        (Evidence.stride d).padas.length = 2 ↔ d = .optional := by cases d <;> decide
    simp only [agentEvidence, h, two, B010.kram_optional_iff]
  | pac b =>
    rw [cooking_choices m q b h]
    cases b <;> simp
  | upaRam =>
    unfold agentEvidence
    rw [h]
    cases q.patient <;> simp [Evidence.padas, B012.select, B012.choices,
      B012.basis, B012.simpleBasis, B012.realize]

theorem series_shape (e : Evidence) :
    e.padas = [.parasmai] ∨ e.padas = [.atmane] ∨
    e.padas = [.parasmai, .atmane] ∨ e.padas = [.atmane, .parasmai] := by
  cases e with
  | nonAgent _ => exact .inr (.inl rfl)
  | stride d => cases d <;> decide
  | cooking d b => cases d <;> cases b <;> decide
  | cessation v => cases v <;> decide

theorem rejected_iff (m : Mood) (q : Request) :
    derive m q = [] ↔ ¬Supported q := by
  rw [← plan_missing m, derive]
  cases plan m q with
  | none => simp
  | some p =>
    rcases series_shape p.evidence with h | h | h | h <;> simp [h]

def suffix (m : Mood) (a : Agreement) (d : Pada) : String :=
  (realize m a d).augment ++ (realize m a d).ending

-- connects: Panini.Batch.B061 | Panini.Batch.B062 | series_separated | For fixed mood and coordinates, both laṭ and loṭ distinguish the two padas even after marker erasure.
theorem series_separated (m : Mood) (a : Agreement) :
    suffix m a .atmane ≠ suffix m a .parasmai := by
  rcases a with ⟨h,n⟩
  cases m <;> cases h <;> cases n <;> decide

theorem distinct_texts (m : Mood) (q : Request) : (texts m q).Nodup := by
  unfold texts derive
  cases plan m q with
  | none => simp
  | some p =>
    have ne := series_separated m p.agreement
    unfold suffix at ne
    rcases series_shape p.evidence with h | h | h | h <;>
      simp [h, finish, ne, Ne.symm ne]

-- connects: Panini.Batch.B010 | Panini.Batch.B014 | branching_iff | The lexical option is visible only with a positive count and the correct role.
-- connects: Panini.Batch.B012 | Panini.Batch.B061 | branching_iff | The valency used to choose upa-ram's pada also gates the competing non-agent readings.
-- connects: Panini.Batch.B011 | Panini.Batch.B062 | branching_iff | The beneficiary test contributes to two real endings even in the imperative.
theorem branching_iff (m : Mood) (q : Request) :
    (texts m q).length = 2 ↔
      q.role = .agent ∧ q.agent.count ≠ 0 ∧ OptionalAgent q := by
  rw [texts, List.length_map, derive, plan_eq]
  cases q.role with
  | agent =>
    simp only [ne_eq, ← controller_missing q.agent q.associate]
    cases controller q.agent q.associate <;> simp [agent_two_iff]
  | object =>
    cases q.patient with
    | none => simp
    | some x => cases he : controller x q.associate <;> simp [he, middlePlan, Evidence.padas]
  | process => cases q.patient <;> simp [middlePlan, Evidence.padas]
  | _ => simp

private theorem same_index (d e : Pada) (a : Agreement) (h : Person) (v : Vacana) :
    B018.selectTing d a.person a.number = B018.selectTing e h v ↔
      d = e ∧ a = ⟨h, v⟩ := by
  constructor
  · intro he
    have hc := congrArg (fun i => B018.classify (.ting i)) he
    simp only [B018.classifyVerbal, Option.some.injEq, Prod.mk.injEq,
      B018.Triplet.verbal.injEq] at hc
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := hc
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    rfl

-- connects: Panini.Batch.B014 | Panini.Batch.B061 | agent_slot_iff | The underlying position is possible precisely when series, controller person and actual count all agree.
-- connects: Panini.Batch.B010 | Panini.Batch.B018 | agent_slot_iff | A lexical grant alone cannot license a different controller's tiṅ.
theorem agent_slot_iff (m : Mood) (q : Request) (hr : q.role = .agent)
    (d : Pada) (h : Person) (v : Vacana) :
    B018.selectTing d h v ∈ (derive m q).map Result.index ↔
      d ∈ (agentEvidence m q).padas ∧ h = B018.agree q.agent.id q.associate ∧
        CountFits q.agent.count v := by
  rw [derive, plan_eq, hr, ← controller_iff]
  cases controller q.agent q.associate with
  | none => simp
  | some a => simp [finish, same_index, ← and_assoc]

-- connects: Panini.Batch.B009 | Panini.Batch.B014 | patient_slot_iff | A taṄ position is recovered exactly for a matching patient and the patient's count, independently of the agent's cardinality.
theorem patient_slot_iff (m : Mood) (q : Request) (hr : q.role = .object)
    (d : Pada) (h : Person) (v : Vacana) :
    B018.selectTing d h v ∈ (derive m q).map Result.index ↔
      ∃ x, q.patient = some x ∧ d = .atmane ∧ h = B018.agree x.id q.associate ∧
        CountFits x.count v := by
  rw [derive, plan_eq, hr]
  cases q.patient with
  | none => simp
  | some x =>
    simp only [Option.some.injEq, exists_eq_left, ← controller_iff]
    cases he : controller x q.associate <;>
      simp [he, middlePlan, Evidence.padas, finish, eq_comm, same_index]
    rw [eq_comm, same_index, eq_comm (a := Pada.atmane)]

/-! ## Reading the pronoun evidence back from a branch -/

def target (q : Request) : Option Nat :=
  match q.role with
  | .agent => some q.agent.id
  | .object => q.patient.map Party.id
  | _ => none

def linked (q : Request) (s : B018.Stem) : Prop :=
  ∃ a, q.associate = some a ∧ target q = some a.participant ∧ a.stem = s

private theorem plan_person {m : Mood} {q : Request} {p : Plan} (hp : plan m q = some p) :
    p.agreement.person = ((target q).map (fun i => B018.agree i q.associate)).getD .prathama := by
  rw [plan_eq] at hp
  unfold target
  cases hr : q.role <;> simp [hr, controller] at hp ⊢
  · cases hn : number q.agent.count <;> simp [hn] at hp
    subst p
    rfl
  · cases ho : q.patient with
    | none => simp [ho] at hp
    | some x =>
      cases hn : number x.count <;> simp [ho, hn] at hp
      subst p
      rfl
  · rw [← hp.2]
    rfl

-- connects: Panini.Batch.B018 | Panini.Batch.B009 | pronoun_iff | Reference to the expressed participant controls person on every branch, including patient and impersonal uses.
-- coverage: 1.4.105 | pronoun_iff | Madhyama exactly for coreferential yuṣmad, spoken or understood.
-- coverage: 1.4.107 | pronoun_iff | Uttama exactly for coreferential asmad, spoken or understood.
-- coverage: 1.4.108 | pronoun_iff | The remaining cases have prathama person in the one-associate model.
theorem pronoun_iff {m : Mood} {q : Request} {x : Result} (hx : x ∈ derive m q) :
    (B018.personAt x.index = .madhyama ↔ linked q .yusmad) ∧
    (B018.personAt x.index = .uttama ↔ linked q .asmad) ∧
    (B018.personAt x.index = .prathama ↔ ¬linked q .yusmad ∧ ¬linked q .asmad) := by
  obtain ⟨p, hp, _, hpers, _⟩ := agreement hx
  rw [hpers, plan_person hp]
  unfold linked
  cases target q with
  | none => simp
  | some i =>
    cases q.associate with
    | none => simp [B018.agree]
    | some a =>
      rcases a with ⟨s,j,k⟩
      by_cases he : j = i
      · subst j
        cases s <;> simp [B018.agree]
      · simp [B018.agree, he, Ne.symm he]

-- connects: Panini.Batch.B018 | Panini.Batch.B062 | imperative_signal | Ā in an actual imperative branch is equivalent to a coreferential asmad, independent of which series won.
-- coverage: 3.4.92 | imperative_signal | Each linked first-person imperative branch has ā and is pit, with no ā in the other persons.
theorem imperative_signal {q : Request} {x : Result} (hx : x ∈ derive .lot q) :
    (x.material.augment = "ā" ↔ linked q .asmad) ∧
    (linked q .asmad → x.material.pit = true) := by
  rw [← (pronoun_iff hx).2.1]
  obtain ⟨⟨⟨h,n⟩,e⟩, _, d, _, rfl⟩ := (mem_derive _ _ _).mp hx
  simp only [finish, B018.personTriplets, realize, B062.imperative]
  cases h <;> cases d <;> simp [person62, spell, sound] <;> decide

-- connects: Panini.Batch.B061 | Panini.Batch.B062 | middle_changes | Compare the whole laṭ and loṭ second-person middle rows before later phonology.
-- coverage: 3.4.90 | middle_changes | The second-person middle dual exhibits the default replacement of e by ām.
-- coverage: 3.4.91 | middle_changes | The two other second-person middle slots have sva and dhvam, compared with se and dhve.
theorem middle_changes (n : Vacana) :
    ((realize .lat ⟨.madhyama, n⟩ .atmane).ending,
     (realize .lot ⟨.madhyama, n⟩ .atmane).ending) =
      match n with
      | .eka => ("se", "sva")
      | .dvi => ("āthe", "āthām")
      | .bahu => ("dhve", "dhvam") := by
  cases n <;> rfl

/-! ## Contrasts at the ending boundary -/

def secondPerson (v : Verb) : Request :=
  {verb := v, agent := ⟨1,1⟩, associate := some ⟨.yusmad, 1, .understood⟩}

-- connects: Panini.Batch.B010 | Panini.Batch.B062 | kram_contrast | Second singular loṭ preserves the kram contrast as two distinct endings, with obligatory and residual controls.
-- coverage: 1.3.38 | kram_contrast | Zeal requires the middle even in unprefixed kram.
-- coverage: 1.3.42 | kram_contrast | Upa-kram distinguishes beginning from ordinary movement.
-- coverage: 3.4.87 | kram_contrast | Parasmaipada second singular imperative has hi before possible later deletion.
theorem kram_contrast :
    texts .lat (secondPerson (.kram .bare .go)) = ["se", "si"] ∧
    texts .lot (secondPerson (.kram .bare .go)) = ["sva", "hi"] ∧
    texts .lot (secondPerson (.kram .bare .zeal)) = ["sva"] ∧
    texts .lot (secondPerson (.kram .upa .begin)) = ["sva"] ∧
    texts .lot (secondPerson (.kram .upa .go)) = ["hi"] := by decide

def cook (b : Benefit) : Request :=
  {verb := .pac b, agent := ⟨4,1⟩, patient := some ⟨7,1⟩,
   associate := some ⟨.asmad, 4, .spoken⟩}

/-- Separate the initial augment from the ending. No contraction of ā
and ai is performed here. -/
-- connects: Panini.Batch.B012 | Panini.Batch.B062 | first_singular | The two choices for explicit agent benefit produce different imperative bodies under the same augment.
-- coverage: 3.4.89 | first_singular | The first singular parasmai branch replaces mi by ni in ordinary loṭ.
-- coverage: 3.4.93 | first_singular | The first singular middle branch has ai after the separate ā augment.
theorem first_singular :
    texts .lat (cook (.intended 4)) = ["e"] ∧
    texts .lat (cook (.intended 7)) = ["mi"] ∧
    texts .lat (cook .explicitSelf) = ["mi", "e"] ∧
    (derive .lot (cook .explicitSelf)).map Result.material =
      [⟨"ā", "ni", true⟩, ⟨"ā", "ai", true⟩] := by decide

def cessation (patient : Option Party) (role : B061.Role) : Request :=
  {verb := .upaRam, agent := ⟨0,1⟩, patient := patient, role := role,
   associate := some ⟨.yusmad, 1, .understood⟩}

-- connects: Panini.Batch.B012 | Panini.Batch.B009 | valency_contrast | Adding a patient removes a kartari option and replaces the impersonal possibility with patient agreement.
-- coverage: 1.3.84 | valency_contrast | Transitive upa-ram is parasmai in the agent reading, with middle retained for the patient.
theorem valency_contrast :
    texts .lat (cessation none .agent) = ["ti", "te"] ∧
    texts .lat (cessation (some ⟨1,2⟩) .agent) = ["ti"] ∧
    texts .lat (cessation none .process) = ["te"] ∧
    texts .lat (cessation (some ⟨1,2⟩) .object) = ["āthe"] ∧
    texts .lat (cessation none .object) = [] ∧
    texts .lat (cessation (some ⟨1,2⟩) .process) = [] ∧
    texts .lat (cessation (some ⟨1,0⟩) .object) = [] ∧
    texts .lat (cessation none .instrument) = [] := by decide

/-- Even knowing the patient count, the agent and the complete pronoun
analysis cannot compensate for deleting the patient's identity. -/
theorem patient_identity_essential :
    ¬ ∃ f : Verb → Party → Option Nat → Option Associate → List String,
      ∀ q : Request, q.role = .object →
        f q.verb q.agent (q.patient.map Party.count) q.associate = texts .lat q := by
  rintro ⟨f, h⟩
  have eq : texts .lat (cessation (some ⟨1,2⟩) .object) =
      texts .lat (cessation (some ⟨2,2⟩) .object) :=
    (h (cessation (some ⟨1,2⟩) .object) rfl).symm.trans
      (h (cessation (some ⟨2,2⟩) .object) rfl)
  exact (by decide : texts .lat (cessation (some ⟨1,2⟩) .object) ≠
    texts .lat (cessation (some ⟨2,2⟩) .object)) eq

end Panini.Grammar.Personal
