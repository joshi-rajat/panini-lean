import Panini.Grammar.Personal
import Panini.Batch.B017
import Panini.Batch.B024
import Panini.Batch.B032
import Panini.Batch.B033

/-!
# From linked arguments to endings in kartari uses

This fragment takes an analysed predicate, including its lexical reading,
argument roles and event token. It computes the selected ending at a
given person and number. For ordinary laṭ it also tests a request for the
synthetic desiderative of that same predicate. A missing result in that
test means that san was unavailable. The analytic alternative to san is
not a finite form of the embedded verb.

An unspoken object still counts for valency. By contrast the instrumental
of sam-car must be heard. For sam-pra-dā, the exceptional use of a third
case instead of a fourth is an explicit feature of a mention, following
the special usage in the Kāśikā. Ordinary case assignment does not infer
that usage. The instrument and the intended owner are separate arguments.

We assume ordinary agent readings without competing lexical rules. No
passive, impersonal, Vedic, stacked san or general preverb parsing is
attempted. Results stop at the intermediate tiṅ substitutions, before
stem changes, reduplication, sandhi or accent.

References (Kāśikā and Nyāsa)
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.53.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.54.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.55.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.56.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.32.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.13.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.18.htm
-/

namespace Panini.Derivation.VoiceRoles

open Panini.Batch
open Panini.Grammar.Personal (Agreement)

structure Mention where
  event : Nat
  who : Nat
  spoken : Bool
  deriving DecidableEq, Repr

inductive RecipientForm where
  | unspoken | ordinary | exceptionalThird
  deriving DecidableEq, Repr

structure Claim where
  fact : B014.Fact Nat
  form : RecipientForm

structure Context where
  action : Nat
  agent : Nat
  marks : List B024.Mark := []
  deriving Repr

/-- The marks record expression by other exponents. A suppressed argument
is retained for valency without an independent case ending in this fragment. -/
def argument (c : Context) (role : B024.Role) (m : Mention) : Option B011.Argument :=
  if m.event ≠ c.action then none else
  let slot : B024.Slot := ⟨m.event,m.who,role⟩
  let cases := B024.assign c.marks slot .plain
  match role with
  | .karman => some ⟨m.who, .object, if m.spoken && cases.contains .acc then .second
                                    else .implicitArg, false⟩
  | .karana => some ⟨m.who, .instrument, if m.spoken && cases.contains .ins then .third
                                       else .implicitArg, false⟩
  | _ => none

def recipients (c : Context) (gift : Nat) (d : Claim) : Option B011.Argument := do
  let (who, role) ← B014.assign ⟨c.action, .give, gift⟩ d.fact
  guard (role = .sampradana)
  let ordinary := B024.assign c.marks ⟨c.action,who,.sampradana⟩ .plain
  let form := match d.form with
    | .unspoken => B011.CaseForm.implicitArg
    | .ordinary => .fourth
    | .exceptionalThird => .third
  return ⟨who, .recipient, if ordinary.contains .dat then form else .implicitArg, false⟩

inductive Hearing where
  | bare | ang | prati (reference : Option B017.Reference)
  deriving DecidableEq, Repr

/-- The verbal analysis is the fallback when the relational use of
prati has no license. The dependent of relational prati is outside the
object list of śru. -/
def reading : Option B017.Reference → B017.Frame
  | none => .other
  | some r => .reference r

def hearingMods : Hearing → List B011.Modifier
  | .bare => []
  | .ang => [.upasarga .ang]
  | .prati r =>
    (B017.analyses .prati (reading r) (some .upasarga)).map fun
      | .kp _ => .relational .prati
      | .fallback _ => .upasarga .prati

inductive Use where
  | udCar (object : Option Mention)
  | samCar (means : List Mention)
  | samPraDa (gift : Nat) (means : List Mention) (claims : List Claim)
  | upaYam (marryingParty : Nat)
  | jna (anu : Bool) (object : Option Mention)
  | sru (link : Hearing)
  | smr | drs | sad | mr | niVis
  | iks | udUbj

def root : Use → B011.Root
  | .udCar _ | .samCar _ => .car
  | .samPraDa .. => .da
  | .upaYam _ => .yam
  | .jna .. => .jna
  | .sru _ => .sru
  | .smr => .smr
  | .drs => .drs
  | .sad => .sad
  | .mr => .mr
  | .niVis => .vis
  | .iks => .iks
  | .udUbj => .ubj

def frame (c : Context) (u : Use) : B011.Frame :=
  let f : B011.Frame := { action := c.action, actor := c.agent, beneficiary := c.agent }
  match u with
  | .udCar obj =>
    { f with
      modifiers := [.upasarga .ud]
      args := obj.toList.filterMap (argument c .karman) }
  | .samCar means =>
    { f with
      modifiers := [.upasarga .sam]
      args := means.filterMap (argument c .karana) }
  | .samPraDa gift means owners =>
    { f with
      modifiers := [.upasarga .sam, .upasarga .pra]
      args := ⟨gift, .object, .implicitArg, false⟩ ::
        (means.filterMap (argument c .karana) ++ owners.filterMap (recipients c gift)) }
  | .upaYam who => { f with modifiers := [.upasarga .upa], sense := .marriage who }
  | .jna anu obj =>
    { f with
      modifiers := if anu then [.upasarga .anu] else []
      args := obj.toList.filterMap (argument c .karman) }
  | .sru h => { f with modifiers := hearingMods h }
  | .niVis => { f with modifiers := [.upasarga .ni] }
  | .udUbj => { f with modifiers := [.upasarga .ud] }
  | _ => f

def series : B011.Pada → B018.Pada
  | .atmane => .atmane
  | .parasmai => .parasmai

def ending (a : Agreement) (d : B011.Pada) : String :=
  Grammar.Personal.suffix .lat a (series d)

def present (c : Context) (u : Use) (a : Agreement) : String :=
  ending a (B011.choose (root u) (frame c u) (.finite .lat))

theorem ending_iff (a : Agreement) (p q : B011.Pada) :
    ending a p = ending a q ↔ p = q := by
  have h : ending a .atmane ≠ ending a .parasmai := Grammar.Personal.series_separated .lat a
  cases p <;> cases q <;> simp [h, Ne.symm h]

def Linked (c : Context) (obj : Option Mention) : Prop :=
  ∃ m ∈ obj.toList, m.event = c.action

private theorem object_iff (c : Context) (obj : Option Mention) :
    (∃ z ∈ obj.toList.filterMap (argument c .karman), z.role = .object) ↔
      Linked c obj := by
  cases obj with
  | none => simp [Linked]
  | some m =>
    by_cases h : m.event = c.action <;> simp [Linked, argument, h]

-- coverage: 1.3.53 | ud_car | An implicit object of this event suffices for ud-car even in the absence of an accusative ending.
-- connects: Panini.Batch.B024 | Panini.Batch.B011 | ud_car | Suppression of case does not remove the object role for valency.
theorem ud_car (c : Context) (obj : Option Mention) (a : Agreement) :
    present c (.udCar obj) a = ending a .atmane ↔ Linked c obj := by
  rw [present, ending_iff]
  exact (B011.ud_car_iff (frame c (.udCar obj)) .lat rfl).trans (object_iff c obj)

def Audible (c : Context) (m : Mention) : Prop :=
  m.event = c.action ∧ m.spoken = true ∧
    ¬ ∃ t ∈ c.marks, t.slot = ⟨m.event,m.who,.karana⟩ ∧ t.via ≠ .sup

-- coverage: 1.3.54 | sam_car | A linked instrumental must be spoken for sam-car, with no other exponent expressing that occurrence.
-- coverage: 2.3.18 | sam_car | The plain means role supplies the instrumental tested by the verbal rule.
-- connects: Panini.Batch.B024 | Panini.Batch.B011 | sam_car | Only a third case surviving the expression check enables the middle ending.
theorem sam_car (c : Context) (ms : List Mention) (a : Agreement) :
    present c (.samCar ms) a = ending a .atmane ↔ ∃ m ∈ ms, Audible c m := by
  rw [present, ending_iff]
  refine (B011.sam_car_iff (frame c (.samCar ms)) .lat List.mem_cons_self).trans ?_
  change (∃ z ∈ ms.filterMap (argument c .karana), z.form = .third) ↔ _
  have aux (m : Mention) :
      (∃ z, argument c .karana m = some z ∧ z.form = .third) ↔ Audible c m := by
    unfold Audible
    rw [← B024.expressed_iff]
    by_cases h : m.event = c.action
    · cases hl : B024.expressed c.marks ⟨m.event,m.who,.karana⟩ <;>
        cases hs : m.spoken <;> simp [argument, B024.assign, B024.roleCases, hs, ← h, hl]
    · simp [argument,h]
  constructor
  · rintro ⟨z,hz,ht⟩
    obtain ⟨m,hm,eq⟩ := List.mem_filterMap.mp hz
    exact ⟨m,hm,(aux m).mp ⟨z,eq,ht⟩⟩
  · rintro ⟨m,hm,ha⟩
    obtain ⟨z,eq,ht⟩ := (aux m).mpr ha
    exact ⟨z,List.mem_filterMap.mpr ⟨m,hm,eq⟩,ht⟩

def SpecialOwner (c : Context) (gift : Nat) (d : Claim) : Prop :=
  d.fact.head = .action c.action ∧ d.fact.relation = .plannedOwnership ∧
  d.fact.second = gift ∧ d.form = .exceptionalThird ∧
    ¬ ∃ t ∈ c.marks, t.slot = ⟨c.action,d.fact.first,.sampradana⟩ ∧ t.via ≠ .sup

private theorem recipient_iff (c : Context) (gift : Nat) (d : Claim) :
    (∃ z, recipients c gift d = some z ∧ z.form = .third ∧ z.role = .recipient) ↔
      SpecialOwner c gift d := by
  have edge : B014.assign ⟨c.action,.give,gift⟩ d.fact =
      if d.fact.head = .action c.action ∧ d.fact.relation = .plannedOwnership ∧
          d.fact.second = gift then some (d.fact.first, .sampradana) else none := by
    cases hr : d.fact.relation <;> simp [B014.assign, B014.orientation, B014.designation, hr]
    by_cases hh : d.fact.head = .action c.action <;> simp [hh]
  unfold SpecialOwner recipients
  rw [edge,← B024.expressed_iff]
  split <;> rename_i h
  · cases hf : d.form <;>
      cases hm : B024.expressed c.marks ⟨c.action,d.fact.first,.sampradana⟩ <;>
      simp [guard,hf,h.1,h.2.1,h.2.2,B024.assign,B024.roleCases,hm]
  · simp [← and_assoc, show ¬ ((d.fact.head = .action c.action ∧
      d.fact.relation = .plannedOwnership) ∧ d.fact.second = gift) by simpa [and_assoc] using h]

-- coverage: 1.3.55 | sam_pra_da | With sam and intervening pra, require the exceptional third on the intended owner of this very gift.
-- coverage: 1.4.32 | sam_pra_da | A gift-related ownership fact must identify this action and this object to supply a recipient.
-- coverage: 2.3.13 | sam_pra_da | Require the ordinary dative license for an unexpressed recipient before the supplied exceptional realization.
-- connects: Panini.Batch.B014 | Panini.Batch.B011 | sam_pra_da | Event and gift determine the recipient before the third-case test. No separate instrumental can complete the condition.
-- connects: Panini.Batch.B014 | Panini.Batch.B024 | sam_pra_da | Only the dative of the identified owner can feed the exceptional mention in the sam-pra-dā analysis.
theorem sam_pra_da (c : Context) (gift : Nat) (ms : List Mention) (ds : List Claim)
    (a : Agreement) :
    present c (.samPraDa gift ms ds) a = ending a .atmane ↔
      ∃ d ∈ ds, SpecialOwner c gift d := by
  rw [present, ending_iff]
  refine (B011.sam_da_iff (frame c (.samPraDa gift ms ds)) .lat).trans ?_
  constructor
  · rintro ⟨_,z,hz,third,owner⟩
    rcases List.mem_cons.mp hz with rfl | h
    · contradiction
    rcases List.mem_append.mp h with h | h
    · obtain ⟨m,_,eq⟩ := List.mem_filterMap.mp h
      unfold argument at eq
      split at eq
      · contradiction
      · cases eq
        contradiction
    obtain ⟨d,hd,eq⟩ := List.mem_filterMap.mp h
    exact ⟨d,hd,(recipient_iff c gift d).mp ⟨z,eq,third,owner⟩⟩
  · rintro ⟨d,hd,ho⟩
    obtain ⟨z,eq,third,owner⟩ := (recipient_iff c gift d).mpr ho
    refine ⟨List.mem_cons_self,z,?_,third,owner⟩
    exact List.mem_cons_of_mem _ (List.mem_append.mpr
      (.inr (List.mem_filterMap.mpr ⟨d,hd,eq⟩)))

-- coverage: 1.3.56 | upa_yam | In the marriage reading of upa-yam, the action's agent must be the marrying party.
-- connects: Panini.Batch.B011 | Panini.Grammar.Personal | upa_yam | The middle laṭ ending identifies equality of agent and marrying party at every fixed slot.
theorem upa_yam (c : Context) (party : Nat) (a : Agreement) :
    present c (.upaYam party) a = ending a .atmane ↔ party = c.agent := by
  rw [present, ending_iff]
  simp [frame, root, B011.choose_iff, B011.licensed, B011.base,
    B011.localGround, B011.Frame.preverbs, B011.forAgent, B011.mark]

/-!
## Optional san on the same event

The object of wishing is an action. Its own direct object, if present,
is a distinct argument. Denial of a *new* middle at 1.3.58 does not
destroy an existing middle from 1.3.45. The present śit environment of
śad and mṛ is not inherited across san.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.7.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.57.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.58.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.59.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.60.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.61.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.62.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.89.htm
  The page title numbers the prati reference rule 89. The Kāśikā entry
  on that page and this project's sūtrapāṭha number it 90.
-/

structure Wish where
  wisher : Nat
  relation : B032.Role

def Eligible (c : Context) (w : Wish) : Prop :=
  w.relation = .object ∧ w.wisher = c.agent

def desiderative (c : Context) (u : Use) (a : Agreement) (w : Wish) : Option String :=
  if some B032.Affix.san ∈ B032.choose .root w.relation (.wish w.wisher c.agent)
  then some (ending a (B011.choose (root u) (frame c u) .san))
  else none

-- coverage: 3.1.7 | desiderative_iff | Project the optional synthetic branch only when the wished-for action is the object of wishing with the same agent.
-- connects: Panini.Batch.B032 | Panini.Batch.B011 | desiderative_iff | Recover the wish relation and the exact licensed series from an observed laṭ ending.
-- connects: Panini.Batch.B011 | Panini.Grammar.Personal | desiderative_iff | Every slot distinguishes the two series even after marker deletion.
theorem desiderative_iff (c : Context) (u : Use) (a : Agreement) (w : Wish) (d : B011.Pada) :
    desiderative c u a w = some (ending a d) ↔
      Eligible c w ∧ B011.choose (root u) (frame c u) .san = d := by
  unfold desiderative
  simp [B032.wish_san, Eligible, ending_iff]

theorem rejected_iff (c : Context) (u : Use) (a : Agreement) (w : Wish) :
    desiderative c u a w = none ↔ ¬ Eligible c w := by
  simp [desiderative,B032.wish_san,Eligible]

-- coverage: 1.3.62 | inherited | For verbs outside the four special desideratives and two suffix-sensitive roots, every eligible wish keeps the ordinary laṭ ending.
-- connects: Panini.Batch.B032 | Panini.Batch.B011 | inherited | Optional san requires a separate license before inheritance of the original series can apply.
theorem inherited (c : Context) (u : Use) (a : Agreement) (w : Wish)
    (hr : root u ∉ [B011.Root.jna,.sru,.smr,.drs,.sad,.mr]) :
    desiderative c u a w = some (present c u a) ↔ Eligible c w := by
  rw [present,desiderative_iff,B011.san_inherits (root u) (frame c u) .lat hr]
  simp

private theorem jna_transitive (c : Context) (anu : Bool) (obj : Option Mention) :
    (frame c (.jna anu obj)).transitive = true ↔ Linked c obj := by
  rw [← object_iff, B011.Frame.transitive, List.any_eq_true]
  simp only [beq_iff_eq,frame]

-- coverage: 1.3.58 | knowledge | The anu exception still allows the inherited middle if no object belongs to the action of knowing.
-- connects: Panini.Batch.B024 | Panini.Batch.B011 | knowledge | A matching unspoken object suffices to defeat the inherited intransitive license.
theorem knowledge (c : Context) (anu : Bool) (obj : Option Mention) (a : Agreement) (w : Wish) :
    desiderative c (.jna anu obj) a w = some (ending a .atmane) ↔
      Eligible c w ∧ (¬ Linked c obj ∨ anu = false) := by
  rw [desiderative_iff, ← jna_transitive c anu obj]
  cases anu
  · simp [B011.choose_iff,root,B011.licensed,B011.extraSan,frame,B011.Frame.preverbs]
  · rw [show root (.jna true obj) = .jna from rfl, B011.anu_jna_iff _ rfl]
    simp [B011.Frame.transitive]

def FreeHearing : Hearing → Prop
  | .bare | .prati (some _) => True
  | _ => False

-- coverage: 1.3.59 | hearing | The verbal readings of prati and āṅ exclude the new san middle. Relational prati does not.
-- coverage: 1.4.90 | hearing | In the reference readings of prati its governed accusative is kept separate from the verb.
-- connects: Panini.Batch.B017 | Panini.Batch.B011 | hearing | Karmapravacanīya analysis overrides a prior verbal link before the śru exception is tested.
theorem hearing (c : Context) (h : Hearing) (a : Agreement) (w : Wish) :
    (desiderative c (.sru h) a w = some (ending a .atmane) ↔
      Eligible c w ∧ FreeHearing h) ∧
    (∀ r, h = .prati (some r) →
      B017.analyses .prati (reading (some r)) (some .upasarga) = [.kp (some .accusative)]) := by
  constructor
  · rw [desiderative_iff, show root (.sru h) = .sru from rfl, B011.sru_san_iff]
    cases h with
    | bare | ang => simp [frame,hearingMods,B011.Frame.preverbs,FreeHearing]
    | prati r =>
      cases r with
      | none => simp [frame,hearingMods,B011.Frame.preverbs,FreeHearing,reading,
          B017.analyses,B017.candidates]
      | some r =>
        have hpre : (frame c (.sru (.prati (some r)))).preverbs = [] := by
          cases r <;> rfl
        simp [hpre,FreeHearing]
  · intro r _
    cases r <;> rfl

def Gain (c : Context) : Use → Prop
  | .jna anu obj => anu = false ∧ Linked c obj
  | .sru h => FreeHearing h
  | .smr | .drs => True
  | _ => False

-- coverage: 1.3.57 | gains_middle | Exactly the represented unblocked uses of jñā, śru, smṛ and dṛś acquire a new middle ending.
-- connects: Panini.Batch.B032 | Panini.Batch.B011 | gains_middle | The direction of a realized change distinguishes san permission from the availability of the analysis.
theorem gains_middle (c : Context) (u : Use) (a : Agreement) (w : Wish) :
    (present c u a = ending a .parasmai ∧
      desiderative c u a w = some (ending a .atmane)) ↔ Eligible c w ∧ Gain c u := by
  have unchanged (hr : root u ∉ [B011.Root.jna,.sru,.smr,.drs,.sad,.mr]) :
      ¬ (present c u a = ending a .parasmai ∧
        desiderative c u a w = some (ending a .atmane)) := by
    rw [present,ending_iff,desiderative_iff,B011.san_inherits _ _ .lat hr]
    rintro ⟨hp,_,ha⟩
    rw [hp] at ha
    contradiction
  cases u with
  | jna anu obj =>
    rw [knowledge,present,ending_iff,← jna_transitive c anu obj]
    have plain : B011.choose .jna (frame c (.jna anu obj)) (.finite .lat) = .parasmai ↔
        (frame c (.jna anu obj)).transitive = true := by
      simp [B011.choose,B011.licensed,B011.base,B011.localGround,B011.forAgent,B011.mark]
    rw [root,plain,Gain,← jna_transitive c anu obj]
    constructor
    · rintro ⟨t,hw,notObj | noAnu⟩
      · exact (notObj t).elim
      · exact ⟨hw,noAnu,t⟩
    · rintro ⟨hw,noAnu,t⟩
      exact ⟨t,hw,.inr noAnu⟩
  | sru h =>
    rw [(hearing c h a w).1]
    simp [present,root,Gain,B011.choose,B011.licensed,B011.base,B011.localGround,
      B011.forAgent,B011.mark]
  | smr | drs | sad | mr =>
    simp [present,ending_iff,desiderative_iff,Gain,root,B011.choose,B011.licensed,B011.base,
      B011.localGround,B011.forAgent,B011.mark,B011.extraSan,B011.hasSit,B011.lungOrLing]
  | _ => exact iff_of_false (unchanged (by simp [root])) (by simp [Gain])

-- coverage: 1.3.60 | loses_middle | Plain śad before the expected śit environment contrasts with the intervening san branch.
-- coverage: 1.3.61 | loses_middle | Mṛ likewise loses its plain present middle with san, with neither luṅ nor liṅ in this domain.
-- connects: Panini.Batch.B011 | Panini.Grammar.Personal | loses_middle | For an eligible wish only these two verbs switch from a plain middle ending to parasmaipada.
theorem loses_middle (c : Context) (u : Use) (a : Agreement) (w : Wish) :
    (present c u a = ending a .atmane ∧
      desiderative c u a w = some (ending a .parasmai)) ↔
      Eligible c w ∧ (u = .sad ∨ u = .mr) := by
  rw [present,ending_iff,desiderative_iff]
  constructor
  · rintro ⟨plain,hw,san⟩
    have hr := (B011.san_change_scope _ _ .lat).2 plain san
    refine ⟨hw,?_⟩
    cases u <;> simp_all only [root,List.mem_cons,List.not_mem_nil,or_false,
      not_false_eq_true,reduceCtorEq,false_or,true_or]
  · rintro ⟨hw,rfl|rfl⟩ <;> exact ⟨rfl,hw,rfl⟩

/-!
## Perfect of īkṣ and ud-ubj

These are the two contrasting examples at 1.3.63. Both begin (before
preverb attachment) with heavy ic. B033 uses SLP1 for the underlying
stems. The output retains the auxiliary identity with the changed ending
in IAST. It does not concatenate the two transliterations. The beneficiary
is set to the agent in both frames, so applying the lexical rule for
independent kṛ to the auxiliary would give the wrong answer for ud-ubj.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.63.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.36.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.40.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.81.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.82.htm
-/

inductive Heavy where
  | iks | udUbj
  deriving DecidableEq, Repr

def Heavy.use : Heavy → Use
  | .iks => .iks
  | .udUbj => .udUbj

def Heavy.stem : Heavy → B033.Stem
  | .iks => B033.root "Ikz"
  | .udUbj => B033.root "ubj"

def auxName : B011.Auxiliary → String
  | .kr => "kf"
  | .bhu => "BU"
  | .asRoot => "as"

/-- Check the complete three-token construction, including the final liṭ.
This preserves the identity of the stem carrying ām. -/
def auxiliary? (r : Heavy) (f : B033.Form) : Option B011.Auxiliary :=
  [B011.Auxiliary.kr,.bhu,.asRoot].find? fun z =>
    f == B033.compound r.stem (auxName z) .liT

def attachments (r : Heavy) (mantra : Bool) : List B011.Auxiliary :=
  (B033.constructions r.stem .liT mantra).filterMap (auxiliary? r)

-- coverage: 3.1.36 | attachments_exact | The long initial vowel of īkṣ and the cluster of ubj both give the non-mantra ām series.
-- coverage: 3.1.40 | attachments_exact | Preserve the three post-ām auxiliaries with the only liṭ token on the auxiliary.
-- connects: Panini.Batch.B033 | Panini.Batch.B011 | attachments_exact | Parsed liṭ constructions give precisely the three auxiliary identities for both roots.
theorem attachments_exact (r : Heavy) (mantra : Bool) :
    attachments r mantra = if mantra then [] else [.kr,.bhu,.asRoot] := by
  cases r <;> cases mantra <;> decide +kernel

def perfect (c : Context) (r : Heavy) (a : Agreement) (mantra : Bool) :
    List (B011.Auxiliary × B061.Ending) :=
  (attachments r mantra).flatMap fun z =>
    let d := B011.choose (root r.use) (frame c r.use) (.am z)
    let p := Grammar.Personal.to61 (series d)
    (B061.forms (.ordinary (auxName z)) .lit p (Grammar.Personal.slot a)).map
      (fun pair => (z,pair.2))

def perfectEnding (a : Agreement) : B011.Pada → B061.Ending
  | .atmane => B061.middle .lit (Grammar.Personal.slot a)
  | .parasmai => B061.perfectActive (Grammar.Personal.slot a)

private theorem refine (z : B011.Auxiliary) (a : Agreement) (d : B011.Pada) :
    (B061.forms (.ordinary (auxName z)) .lit (Grammar.Personal.to61 (series d))
      (Grammar.Personal.slot a)).map (fun pair => (z,pair.2)) =
      [(z, perfectEnding a d)] := by
  cases d <;> rfl

private theorem perfect_distinct (a : Agreement) (d e : B011.Pada) :
    perfectEnding a d = perfectEnding a e ↔ d = e := by
  rcases a with ⟨p,n⟩
  cases p <;> cases n <;> cases d <;> cases e <;> decide

-- connects: Panini.Batch.B033 | Panini.Batch.B061 | mem_perfect | A perfect ending occurs on exactly the auxiliary analyzed from the supplied ām construction.
-- connects: Panini.Batch.B011 | Panini.Batch.B061 | mem_perfect | The two series of perfect substitutions remain distinguishable in every fixed slot.
theorem mem_perfect (c : Context) (r : Heavy) (a : Agreement) (mantra : Bool)
    (z : B011.Auxiliary) (d : B011.Pada) :
    (z,perfectEnding a d) ∈ perfect c r a mantra ↔
      mantra = false ∧ B011.choose (root r.use) (frame c r.use) (.am z) = d := by
  have mem : z ∈ attachments r mantra ↔ mantra = false := by
    rw [attachments_exact]
    cases z <;> cases mantra <;> decide
  rw [← mem, perfect, List.mem_flatMap]
  constructor
  · rintro ⟨q,hq,eq⟩
    rw [refine,List.mem_singleton,Prod.mk.injEq] at eq
    obtain ⟨rfl,eq⟩ := eq
    exact ⟨hq,((perfect_distinct a _ _).mp eq).symm⟩
  · rintro ⟨h,eq⟩
    refine ⟨z,h,?_⟩
    rw [refine,eq]
    exact List.mem_cons_self

-- coverage: 1.3.63 | auxiliary_middle | Only kṛ reflects the base's middle in these two licensed perfect constructions, even with the agent receiving the fruit.
-- connects: Panini.Batch.B011 | Panini.Grammar.Personal | auxiliary_middle | Recover the series of the uncompounded laṭ ending from the perfect of kṛ in the selected two-root sample.
theorem auxiliary_middle (c : Context) (r : Heavy) (a : Agreement) (mantra : Bool)
    (z : B011.Auxiliary) :
    (z,perfectEnding a .atmane) ∈ perfect c r a mantra ↔
      mantra = false ∧ z = .kr ∧ present c r.use a = ending a .atmane := by
  rw [mem_perfect,B011.am_auxiliary_iff,present,ending_iff]
  cases r <;> rfl

-- coverage: 3.4.81 | perfect_thirds | The īkṣ branch with kṛ reaches the marked eś and irec replacements in third singular and plural.
-- coverage: 3.4.82 | perfect_thirds | All other third singular branches in this sample reach ṇal and the active plurals reach us.
theorem perfect_thirds (c : Context) (r : Heavy) :
    let cite := fun a => (perfect c r a false).map fun z => z.2.citation
    cite ⟨.prathama,.eka⟩ = [if r = .iks then "eś" else "ṇal","ṇal","ṇal"] ∧
    cite ⟨.prathama,.bahu⟩ = [if r = .iks then "irec" else "us","us","us"] := by
  cases r <;> exact ⟨rfl,rfl⟩

theorem agent_benefit_does_not_transfer (c : Context) (a : Agreement) :
    B011.forAgent .kr (frame c .udUbj) = true ∧
    (.kr, perfectEnding a .parasmai) ∈ perfect c .udUbj a false ∧
    (.kr, perfectEnding a .atmane) ∉ perfect c .udUbj a false := by
  rw [mem_perfect,mem_perfect]
  exact ⟨by simp [B011.forAgent,B011.mark,frame],⟨rfl,rfl⟩,fun h => by cases h.2⟩

/-! ## Recovering the controller and the selected desiderative series

We use the one-pronoun agreement domain of Grammar.Personal. The
controller is the same person as the wisher on every successful path.
The inverse is for the intermediate laṭ ending, before later changes.
-/

def requested (c : Context) (u : Use) (w : Wish) (count : Nat)
    (pronoun : Option B018.Associate) : Option String := do
  let a ← Grammar.Personal.controller ⟨c.agent,count⟩ pronoun
  desiderative c u a w

private theorem grid (a b : Agreement) (p q : B011.Pada) :
    ending a p = ending b q ↔ a = b ∧ p = q := by
  rcases a with ⟨h,n⟩
  rcases b with ⟨g,m⟩
  cases h <;> cases g <;> cases n <;> cases m <;> cases p <;> cases q <;> decide

-- connects: Panini.Grammar.Personal | Panini.Batch.B032 | requested_iff | A single participant controls the pronoun resolution and both agent positions in the wish analysis.
-- connects: Panini.Batch.B018 | Panini.Batch.B011 | requested_iff | At this intermediate stage the sound string recovers person, number and the desiderative series jointly.
theorem requested_iff (c : Context) (u : Use) (w : Wish) (count : Nat)
    (pronoun : Option B018.Associate) (a : Agreement) (d : B011.Pada) :
    requested c u w count pronoun = some (ending a d) ↔
      (a.person = B018.agree c.agent pronoun ∧ Grammar.Personal.CountFits count a.number) ∧
      Eligible c w ∧ B011.choose (root u) (frame c u) .san = d := by
  rw [← Grammar.Personal.controller_iff ⟨c.agent,count⟩ pronoun a.person a.number]
  unfold requested
  cases hc : Grammar.Personal.controller ⟨c.agent,count⟩ pronoun with
  | none => simp
  | some b =>
    change desiderative c u b w = some (ending a d) ↔
      some b = some a ∧ Eligible c w ∧ B011.choose (root u) (frame c u) .san = d
    simp [desiderative,B032.wish_san,grid,Eligible,and_assoc,and_comm,and_left_comm]

private def demo : Context := ⟨10,7,[]⟩
private def self : Wish := ⟨7,.object⟩
private def third : Agreement := ⟨.prathama,.eka⟩

theorem role_examples :
    let means : Mention := ⟨10,2,true⟩
    let owner : Claim := ⟨⟨.action 10,4,.plannedOwnership,3⟩,.exceptionalThird⟩
    let muted : Context := {demo with marks := [⟨⟨10,2,.karana⟩,.krt⟩]}
    present demo (.udCar (some ⟨10,2,false⟩)) third = "te" ∧
    present demo (.udCar (some ⟨11,2,true⟩)) third = "ti" ∧
    present demo (.samCar [means]) third = "te" ∧
    present muted (.samCar [means]) third = "ti" ∧
    present demo (.samPraDa 3 [means] [{owner with form := .ordinary}]) third = "ti" ∧
    present demo (.samPraDa 2 [means] [owner]) third = "ti" ∧
    present demo (.samPraDa 3 [] [owner]) third = "te" ∧
    present demo (.upaYam 8) third = "ti" ∧
    present demo (.upaYam 7) third = "te" := by decide +kernel

theorem desiderative_examples :
    requested demo (.jna true none) self 1 none = some "te" ∧
    requested demo (.jna true (some ⟨10,5,false⟩)) self 1 none = some "ti" ∧
    requested demo (.sru (.prati none)) self 1 none = some "ti" ∧
    requested demo (.sru (.prati (some .landmark))) self 1 none = some "te" ∧
    requested demo .sad self 1 none = some "ti" ∧
    requested demo .mr self 1 none = some "ti" ∧
    requested demo .niVis self 2 none = some "āte" ∧
    requested demo .drs self 0 none = none ∧
    requested demo .drs ⟨6,.object⟩ 1 none = none ∧
    requested demo .drs ⟨7,.instrument⟩ 1 none = none := by decide +kernel

end Panini.Derivation.VoiceRoles
