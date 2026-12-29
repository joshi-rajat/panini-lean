import Panini.Grammar.Roles
import Panini.Grammar.Paradigm
import Panini.Derivation.VoiceBeneficiary

/-!
# Causation and the identity of the agent

We take B015's local control graph of a single action before ṇic.
Participant identifiers persist when an instigator is introduced. The
finite verb in the new clause expresses the instigator as agent. We ask
about independent common nouns with ordinary kāraka cases and no other
expression of those roles. The cases of other objects, passive analyses,
nested causation and vārttika extensions of the root lists are excluded.

For the five causatives below, assume a human causee and the specified
simple verb senses. The causee is named by an ordinary masculine short-a
noun of the kind covered by Paradigm. The input base omits that final a,
and the count column is supplied. Nominal words are shown at pause. The
other observation is Personal's intermediate laṭ or loṭ suffix for the
causer, with the separate augment if present. These are observations at
two different sites, not a reconstructed sentence.

Readings and examples from the Kāśikā and Nyāsa
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.52.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.53.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.54.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.55.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.1.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.2.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.18.htm
-/

namespace Panini.Derivation.Agency

open Batch Grammar
open B015 (SimpleVerb)
open B063 (Case Count)
open Personal (Agreement Mood controller suffix from12)

structure Link where
  before : B015.Scene
  token : Nat
  causer : VoiceBeneficiary.Scene
  causee : Nat

def Link.mover (l : Link) : Nat := l.causer.agent.id

def Ready (l : Link) : Prop :=
  l.mover ≠ l.causee ∧ B015.baseAgent l.before l.causee = some .kartr

instance (l : Link) : Decidable (Ready l) := by unfold Ready; infer_instance

-- coverage: 1.4.54 | ready_iff | The original agent in this control model must participate with no incoming dependency.
theorem ready_iff (l : Link) :
    Ready l ↔ l.mover ≠ l.causee ∧ l.causee ∈ l.before.participants ∧
      ∀ x, (x,l.causee) ∉ l.before.controls := by
  rw [Ready, B015.independent_agent]

/-- A single finite exponent expresses only the causer's agent relation.
The instigator's co-designation hetu is not a second case-bearing role. -/
def active (event agent x : Nat) (n : Count) : List B015.Role → List Case
  | [.kartr] | [.kartr,.hetu] =>
    Roles.rows [⟨⟨event,agent,.kartr⟩,.ting⟩] ⟨event,x,.kartr⟩ .plain (Roles.nominalCount n)
  | [.karman] =>
    Roles.rows [⟨⟨event,agent,.kartr⟩,.ting⟩] ⟨event,x,.karman⟩ .plain (Roles.nominalCount n)
  | _ => []

def casesFor (l : Link) (v : SimpleVerb) (x : Nat) (n : Count) : List Case :=
  (B015.causative l.before v l.mover l.causee x).flatMap (active l.token l.mover x n)

private theorem active_object (e a x : Nat) (n : Count) :
    active e a x n [.karman] = [.acc] := by
  simp [active, Roles.ordinary_object, B024.expressed]

private theorem active_agent (e a x : Nat) (n : Count) :
    active e a x n [.kartr] = [if x = a then .nom else .instr] := by
  by_cases h : x = a
  · subst x
    cases n <;> simp [active, Roles.rows, B024.expressed, B026.nominal, B026.links,
      B026.inflect, Roles.nominalRow]
  · simp [active, Roles.rows, B024.expressed, h, Ne.symm h, B024.assign,
      B024.roleCases, Roles.localRow]

-- connects: Panini.Batch.B015 | Panini.Grammar.Roles | mover_cases | Two simultaneous names produce one nominative on the separately mentioned instigator.
-- coverage: 1.4.55 | mover_cases | A distinct instigator of the independent participant receives both names before case assignment.
theorem mover_cases (l : Link) (v : SimpleVerb) (n : Count) :
    B015.causative l.before v l.mover l.causee l.mover =
      (if Ready l then [[.kartr,.hetu]] else []) ∧
    casesFor l v l.mover n = if Ready l then [.nom] else [] := by
  have hh : B015.causative l.before v l.mover l.causee l.mover =
      (if Ready l then [[.kartr,.hetu]] else []) := by simp [B015.causative, Ready]
  refine ⟨hh, ?_⟩
  rw [casesFor, hh]
  split
  · simpa using active_agent l.token l.mover l.mover n
  · rfl

def projected : SimpleVerb → List Case
  | .hr | .kr => [.instr,.acc]
  | .pac => [.instr]
  | _ => [.acc]

-- connects: Panini.Batch.B015 | Panini.Batch.B024 | causee_cases | The same participant enters the unexpressed agent or object row according to the original root.
-- coverage: 1.4.52 | causee_cases | The ten B015 representatives of the five classes force one accusative for the original agent.
-- coverage: 1.4.53 | causee_cases | For hṛ and kṛ the original agent has instrumental and accusative analyses under the causer's finite mark.
-- coverage: 2.3.18 | causee_cases | The retained causee is an unexpressed agent distinct from the agent expressed by tiṅ.
theorem causee_cases (l : Link) (v : SimpleVerb) (n : Count) :
    casesFor l v l.causee n = if Ready l then projected v else [] := by
  by_cases h : Ready l
  · obtain ⟨ne, ha⟩ := h
    cases v <;> simp [casesFor, B015.causative, Ready, ha, ne, Ne.symm ne, projected,
      active_object, active_agent]
  · unfold Ready at h
    simp only [casesFor, B015.causative, Ready, if_neg h, List.flatMap_nil]


/-! ## Shared case and ending decisions

The transitive readings are kṛ 'make' with a non-verbal object, pac
'cook', bhuj 'eat' and budh 'understand'. The fifth reading is ās 'sit'.
The original object list is supplied as a list of non-person themes.
The frame for the B012 exceptions is built before adding the causee
to the set of possible objects. All readings are bare, single causatives.
A linked word is specifically a separate signal of benefit to the causer.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.74.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.77.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.86.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.87.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.88.htm
-/

inductive Reading where
  | make | cook | eat | understand | sit
  deriving DecidableEq, Repr

def Reading.simple : Reading → SimpleVerb
  | .make => .kr
  | .cook => .pac
  | .eat => .bhuj
  | .understand => .budh
  | .sit => .sit

def Reading.root : Reading → B012.CRoot
  | .make => .kr
  | .cook => .pac
  | .eat => .bhuj
  | .understand => .budh
  | .sit => .aas

def Fits (l : Link) (v : Reading) : Prop :=
  (v = .sit ↔ l.before.objects = []) ∧
  (l.causer.expressed = true → l.causer.beneficiary = l.mover)

instance (l : Link) (v : Reading) : Decidable (Fits l v) := by unfold Fits; infer_instance

def original (l : Link) : B012.Frame :=
  ⟨.person, l.before.objects.head?.map (fun _ => .thing), false⟩

def padas (l : Link) (v : Reading) : List B018.Pada :=
  (B012.select .agent (.nic v.root .bare (original l)) l.causer.fruit).map from12

def licensed : Reading → B012.Fruit → List B018.Pada
  | .make, f | .cook, f => (B012.byFruit f).map from12
  | _, _ => [.parasmai]

-- connects: Panini.Batch.B015 | Panini.Batch.B012 | padas_eq | Original object presence controls the transitivity test before causative reassignment.
-- coverage: 1.3.74 | padas_eq | Bare kṛ and pac with a non-person object retain the causer-benefit choice.
-- coverage: 1.3.86 | padas_eq | The listed root budh yields only parasmaipada in this finite causative use.
-- coverage: 1.3.87 | padas_eq | Ingestion bhuj overrides the fruit choice in its transitive causative.
-- coverage: 1.3.88 | padas_eq | The human original agent of intransitive ās triggers the override despite later causee object status.
theorem padas_eq (l : Link) (v : Reading) (h : Fits l v) :
    padas l v = licensed v l.causer.fruit := by
  have ho := h.1
  unfold padas original
  cases v <;> cases hs : l.before.objects <;> first | rfl | simp [hs] at ho

/-- A noun and a personal suffix. The order of rows follows B015 and
the order within each row follows B012. -/
def pairings (base : String) (n : Count) (m : Mood) (a : Agreement)
    (rows : List Case) (ds : List B018.Pada) : List (String × String) :=
  rows.flatMap fun c =>
    ds.map fun d => (Paradigm.form base .masc c n, suffix m a d)

def observe (l : Link) (v : Reading) (base : String) (n : Count) (m : Mood) :
    List (String × String) :=
  if Fits l v then
    match controller l.causer.agent l.causer.associate with
    | none => []
    | some a => pairings base n m a (casesFor l v.simple l.causee n) (padas l v)
  else []

variable {l : Link} {a : Agreement}

-- connects: Panini.Batch.B015 | Panini.Batch.B012 | observe_eq | Original roles and original valency for one lexical reading jointly determine the options.
-- connects: Panini.Grammar.Paradigm | Panini.Grammar.Personal | observe_eq | The nominal word inflects the causee while agreement of the suffix belongs to the causer.
theorem observe_eq (v : Reading) (base : String) (n : Count) (m : Mood)
    (h : controller l.causer.agent l.causer.associate = some a) :
    observe l v base n m = if Ready l ∧ Fits l v then
      pairings base n m a (projected v.simple) (licensed v l.causer.fruit) else [] := by
  by_cases f : Fits l v
  · rw [observe, if_pos f, h, causee_cases, padas_eq l v f]
    by_cases r : Ready l <;> simp [r,f,pairings]
  · simp [observe,f]

/-- Even dual words distinguish these two cases. This uses the
spelling theorem, including the oblique nasal calculation. -/
theorem distinct_nouns (base : String) (n n' : Count) :
    Paradigm.form base .masc .instr n ≠ Paradigm.form base .masc .acc n' := by
  intro h
  have hi := Paradigm.form_mem base .masc .instr n
  have hc := Paradigm.form_mem base .masc .acc n'
  rw [← h] at hc
  have mem := (Paradigm.syncretism_iff base .masc .instr .acc n n').mp ⟨_,hi,hc⟩
  cases n <;> simp [Paradigm.readings] at mem

private theorem table (v : Reading) (base : String) (n : Count) (m : Mood)
    (a : Agreement) (f : B012.Fruit) :
    let t := pairings base n m a (projected v.simple) (licensed v f)
    t.Nodup ∧ t ≠ [] ∧ (t.length = 4 ↔ v = .make ∧ f = .byWord) := by
  have ne := distinct_nouns base n n
  have sep := Ne.symm (Personal.series_separated m a)
  cases v <;> cases f <;>
    simp [pairings, projected, Reading.simple, licensed, B012.byFruit, from12, ne, sep]

theorem distinct (l : Link) (v : Reading) (base : String) (n : Count) (m : Mood) :
    (observe l v base n m).Nodup := by
  cases h : controller l.causer.agent l.causer.associate with
  | none => simp [observe,h]
  | some a =>
    rw [observe_eq v base n m h]
    split
    · exact (table v base n m a _).1
    · simp

theorem success (l : Link) (v : Reading) (base : String) (n : Count) (m : Mood) :
    observe l v base n m ≠ [] ↔
      Ready l ∧ Fits l v ∧ l.causer.agent.count ≠ 0 := by
  simp only [ne_eq, ← Personal.controller_missing l.causer.agent l.causer.associate]
  cases h : controller l.causer.agent l.causer.associate with
  | none => simp [observe,h]
  | some a =>
    rw [observe_eq v base n m h]
    have t := (table v base n m a l.causer.fruit).2.1
    by_cases hr : Ready l <;> by_cases hf : Fits l v <;> simp [hr,hf,t]

-- connects: Panini.Derivation.VoiceBeneficiary | Panini.Batch.B015 | four_iff | Two realizations of a single independent causee combine with a separate expression of benefit to the distinct causer.
-- coverage: 1.3.77 | four_iff | In the five-reading sample only linked self-benefit for making yields two suffixes for each of two nominal words.
theorem four_iff (l : Link) (v : Reading) (base : String) (n : Count) (m : Mood) :
    (observe l v base n m).length = 4 ↔
      Ready l ∧ Fits l v ∧ l.causer.agent.count ≠ 0 ∧
      v = .make ∧ l.causer.beneficiary = l.mover ∧ l.causer.expressed = true := by
  simp only [ne_eq, ← Personal.controller_missing l.causer.agent l.causer.associate]
  cases h : controller l.causer.agent l.causer.associate with
  | none => simp [observe,h]
  | some a =>
    rw [observe_eq v base n m h]
    have fruit : l.causer.fruit = .byWord ↔
        l.causer.beneficiary = l.mover ∧ l.causer.expressed = true := by
      by_cases hb : l.causer.beneficiary = l.causer.agent.id <;>
        simp [VoiceBeneficiary.Scene.fruit, Link.mover, hb]
    have t := (table v base n m a l.causer.fruit).2.2
    rw [fruit] at t
    by_cases hr : Ready l <;> by_cases hf : Fits l v <;> simp [hr,hf,t]


/-! ## From a plain object to an agent

In the dṛś comparison of VoiceBeneficiary, construct the former
object list from the underlying seeing event. Zero in the supplied
ranking includes both indifference and aversion. A mere bystander
with zero rank and no perception is not an object in this model.
The two action identifiers are compared independently of personal
identities. The new frame has no additional object.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.49.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.50.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.67.htm
-/

def seen (f : B015.Pursuit) : List B011.Argument :=
  f.affected.filterMap fun x =>
    if B015.direct .see f x = some .karman then some ⟨x,.object,.implicitArg,false⟩ else none

private theorem seen_iff (f : B015.Pursuit) (x : Nat) (e : Nat) :
    (∃ t ∈ seen f, t.role = .object ∧ t.who = x) ↔
      Roles.Target.Eligible ⟨e,.see,f,x⟩ := by
  let q : Roles.Target := ⟨e,.see,f,x⟩
  have eq : B015.direct .see f x = some .karman ↔ q.Eligible := Roles.eligible_iff q
  constructor
  · rintro ⟨t,ht,_,h⟩
    obtain ⟨y,_,hy⟩ := List.mem_filterMap.mp ht
    split at hy
    · rename_i obj
      cases hy
      exact eq.mp (h ▸ obj)
    · contradiction
  · intro eligible
    exact ⟨⟨x,.object,.implicitArg,false⟩,
      List.mem_filterMap.mpr ⟨x, eligible.1, if_pos (eq.mpr eligible)⟩,rfl,rfl⟩

def display (f : B015.Pursuit) (old current : Nat) (s : VoiceBeneficiary.Scene) :
    List String :=
  VoiceBeneficiary.texts .lat s (.compare .see ⟨old, seen f⟩ current [])

/-- The previous actor determines the ranking. The previously seen
participant, when promoted to the new agent, controls the pronoun. -/
-- connects: Panini.Grammar.Roles | Panini.Derivation.VoiceBeneficiary | transfer_from_seen | A realized second singular middle exposes eligibility as a former object, even with no supplied case ending.
-- connects: Panini.Batch.B015 | Panini.Batch.B011 | transfer_from_seen | The role-transfer comparison uses the object list obtained from the original actor's ranking and perception.
-- coverage: 1.4.49 | transfer_from_seen | Positive desire licenses the transferred participant only at a maximum among the original actor's affected participants.
-- coverage: 1.4.50 | transfer_from_seen | At zero desire the participant must actually have been perceived for this later dṛś middle.
-- coverage: 1.3.67 | transfer_from_seen | In the other-benefiting dṛś comparison with no new object, a promoted former object must belong to the same underlying action.
theorem transfer_from_seen (f : B015.Pursuit) (old current : Nat)
    (s : VoiceBeneficiary.Scene) :
    "se" ∈ display f old current s ↔
      (∃ t, s.associate = some ⟨.yusmad,s.agent.id,t⟩) ∧ s.agent.count = 1 ∧
      s.expressed = false ∧ s.beneficiary ≠ s.agent.id ∧ old = current ∧
      s.agent.id ∈ f.affected ∧
      ((0 < f.wish f.actor s.agent.id ∧
        ∀ y ∈ f.affected, f.wish f.actor y ≤ f.wish f.actor s.agent.id) ∨
        (f.wish f.actor s.agent.id = 0 ∧ f.effect s.agent.id = .perceived)) := by
  rw [display, VoiceBeneficiary.transfer_se]
  simp [seen_iff f s.agent.id old, Roles.Target.Eligible, Roles.Action.event, B015.normalEffect]

/-! ## When two object cases occur together

Query one origin edge in B015's milking or requesting frame. The
speaker either leaves the source unspecified or has already assigned
it apādāna. Only object cases are queried here. A failed object query
does not supply a default nominal row or decide another kāraka's case.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.51.htm
-/

def objectCases (e agent x : Nat) (n : Count) (answer : Option B015.Role) : List Case :=
  if answer = some .karman then active e agent x n [.karman] else []

def linked (v : B015.Event) (f : B015.Pursuit) (e source theme : Nat)
    (specified : Bool) (ns nt : Count) : List Case × List Case :=
  let prior := if specified then some B015.Role.apadana else none
  (objectCases e f.actor source ns (B015.secondary v f [(source,theme)] source prior),
   objectCases e f.actor theme nt (B015.direct v f theme))

-- connects: Panini.Batch.B015 | Panini.Grammar.Roles | linked_iff | A single origin edge contributes two object rows only with a properly ranked theme and no separate source designation.
-- coverage: 1.4.51 | linked_iff | In duh and yāc a distinct unspecified source joins a positively maximal goal as an object.
-- coverage: 2.3.2 | linked_iff | The finite agent mark leaves both correlated objects unexpressed, so both take accusative.
theorem linked_iff (v : B015.Event) (f : B015.Pursuit) (e source theme : Nat)
    (specified : Bool) (ns nt : Count) :
    linked v f e source theme specified ns nt = ([.acc],[.acc]) ↔
      specified = false ∧ v ∈ [.milk,.beg] ∧ theme ≠ source ∧ theme ∈ f.affected ∧
      0 < f.wish f.actor theme ∧ ∀ y ∈ f.affected, f.wish f.actor y ≤ f.wish f.actor theme := by
  have query (x : Nat) (n : Count) (role : Option B015.Role) :
      objectCases e f.actor x n role = [.acc] ↔ role = some .karman := by
    simp [objectCases, active_object]
  cases specified
  · simp only [linked, Bool.false_eq_true, if_false, Prod.mk.injEq, query, B015.secondary_object,
      List.mem_singleton, Prod.mk.injEq, true_and, exists_eq_left, and_self]
    exact ⟨fun h => h.1,fun h => ⟨h,
      (B015.intended_object _ _ _ h.2.2.2.1).mpr ⟨h.2.2.1,h.2.2.2.2⟩⟩⟩
  · simp [linked, query, B015.specified_source_preserved]


/-! ## Reading back a joint observation -/

private theorem middle_acc (v : Reading) (base : String) (n n' : Count) (m : Mood)
    (a : Agreement) (f : B012.Fruit) :
    (Paradigm.form base .masc .acc n', suffix m a .atmane) ∈
      pairings base n m a (projected v.simple) (licensed v f) ↔
        v = .make ∧ n' = n ∧ f ≠ .other := by
  have ne := distinct_nouns base n n'
  have ne' := Ne.symm ne
  have sep := Personal.series_separated m a
  have ac : Paradigm.form base .masc .acc n' = Paradigm.form base .masc .acc n ↔ n' = n := by
    constructor
    · intro eq
      have obs := Paradigm.form_mem base .masc .acc n'
      rw [eq] at obs
      exact Paradigm.masculine_number obs (Paradigm.form_mem base .masc .acc n)
    · exact fun h => h ▸ rfl
  cases v <;> cases f <;>
    simp [pairings, projected, Reading.simple, licensed, B012.byFruit, from12, ac, ne', sep]

/-- In these five readings a middle suffix alone also permits cooking,
and an accusative alone also permits feeding. Jointly they identify kṛ.
Even a dual accusative, syncretic with nominative in the general
paradigm, recovers the original participant's number here. -/
-- connects: Panini.Grammar.Paradigm | Panini.Batch.B012 | middle_acc_iff | The observed causee word and middle suffix together identify both lexical choice and principal beneficiary in this finite sample.
theorem middle_acc_iff (v : Reading) (base : String) (n n' : Count) (m : Mood)
    (h : controller l.causer.agent l.causer.associate = some a) :
    (Paradigm.form base .masc .acc n', suffix m a .atmane) ∈ observe l v base n m ↔
      Ready l ∧ Fits l v ∧ v = .make ∧ n' = n ∧ l.causer.beneficiary = l.mover := by
  rw [observe_eq v base n m h]
  have fruit : l.causer.fruit ≠ .other ↔ l.causer.beneficiary = l.mover := by
    by_cases hb : l.causer.beneficiary = l.causer.agent.id <;>
      cases he : l.causer.expressed <;> simp [VoiceBeneficiary.Scene.fruit, Link.mover, hb, he]
  by_cases hr : Ready l <;> by_cases hf : Fits l v <;>
    simp [hr,hf,middle_acc,fruit]

def sample : Link :=
  {before := {participants := [3,4,5], controls := [(3,4),(3,5)], objects := [4]},
   token := 11, causer := VoiceBeneficiary.signalled, causee := 3}

theorem making :
    observe sample .make "sevak" .sg .lat =
      [("sevakena","si"), ("sevakena","se"), ("sevakam","si"), ("sevakam","se")] ∧
    observe sample .cook "sevak" .sg .lat =
      [("sevakena","si"), ("sevakena","se")] ∧
    observe sample .eat "sevak" .sg .lat = [("sevakam","si")] ∧
    observe sample .understand "sevak" .du .lot = [("sevakau","hi")] := by
  decide

theorem control_contrasts :
    let noObject := {sample with before := {participants := [3], controls := []}}
    observe noObject .sit "sevak" .pl .lat = [("sevakān","si")] ∧
    observe noObject .make "sevak" .sg .lat = [] ∧
    observe sample .sit "sevak" .sg .lat = [] ∧
    observe {sample with causee := 5} .make "sevak" .sg .lat = [] ∧
    observe {sample with causer := {sample.causer with agent := ⟨3,1⟩, beneficiary := 3}}
      .make "sevak" .sg .lat = [] := by
  decide

theorem origin_contrasts :
    linked .milk B015.milking 9 1 2 false .sg .sg = ([.acc],[.acc]) ∧
    linked .milk B015.milking 9 1 2 true .sg .sg = ([],[.acc]) ∧
    linked .milk B015.milking 9 2 2 false .sg .sg = ([],[.acc]) := by
  decide

theorem unintended_contrasts :
    let f : B015.Pursuit := ⟨3,[7,8],fun _ _ => 0,
      fun x => if x = 7 then .perceived else .accompanying⟩
    display f 1 1 VoiceBeneficiary.paidActor = ["se"] ∧
    display {f with effect := fun _ => .accompanying} 1 1 VoiceBeneficiary.paidActor = ["si"] ∧
    display f 1 2 VoiceBeneficiary.paidActor = ["si"] ∧
    display {f with wish := fun _ x => if x = 7 then 1 else 2}
      1 1 VoiceBeneficiary.paidActor = ["si"] := by
  decide

end Panini.Derivation.Agency
