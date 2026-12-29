import Std

/-!
# A restricted pada selection procedure for Aṣṭādhyāyī 1.3.53–72

The input is an analysed *kartari* use. The procedure selects an ending
series. It does not produce a word form. The caller identifies the lexical
entry, the sense, the arguments of this predicate, the role of each particle,
the principal fruit and any relevant comparison between two uses of a verb.
Natural numbers identify participants or actions within these analyses.

Only the illustrated readings are intended. Assume a licensed formation,
at most one upasarga except for sam + ud and sam + pra at 54–55, no competing
rules outside those specified here, and no optional alternatives. In
particular, the parasmaipada result is the residual choice in this fragment.
The model of san is for a single derivational step on a plain root. The ām
branch presupposes that ām is licensed. Other suffixes, Vedic uses, and
stacked causatives are outside the model.

Primary reference throughout is the Kāśikāvṛtti and, where indicated,
the Nyāsa at each number in the Sanskrit Documents edition
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.53.htm
through
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.72.htm
See also Bhaṭṭoji's Siddhāntakaumudī, SK 2726–2740
https://www.premabase.com/siddhanta-kaumudi/p61/textbook/index.html
-/

namespace Panini.Batch.B011

inductive Pada where
  | atmane | parasmai
  deriving DecidableEq, Repr

inductive Root where
  | car | da | yam | jna | sru | smr | drs | sad | mr
  | vis | si | bhu | iks | ubj
  | yuj | ksnu | bhujRudh | bhujTud
  | bhi | smi | grdh | vanc | liDiv | liKry | kr | vac
  | yaj | pac | su
  deriving DecidableEq, Repr

inductive Particle where
  | ud | sam | upa | pra | anu | prati | ang | ni | vi
  deriving DecidableEq, Repr

inductive Modifier where
  | upasarga (p : Particle)
  | relational (p : Particle)
  | mithya | susthu
  deriving DecidableEq, Repr

inductive Role where
  | object | instrument | recipient | other
  deriving DecidableEq, Repr

inductive CaseForm where
  | implicitArg | second | third | fourth | other
  deriving DecidableEq, Repr

/-- A kāraka can be present even when no case ending is heard. -/
structure Argument where
  who : Nat
  role : Role
  form : CaseForm := .implicitArg
  sacrificialVessel : Bool := false
  deriving Repr

inductive Sense where
  | ordinary
  | marriage (marryingParty : Nat)
  | protection | consumption | experience
  | longingRecollection
  | fear (source : Nat) | wonder (source : Nat)
  | deception | honour | humiliation
  deriving DecidableEq, Repr

/-- The principal result of the act is distinguished from incidental returns
such as payment to a priest or cook (Kāśikā 1.3.72). -/
structure Frame where
  actor : Nat := 0
  beneficiary : Nat := 1
  paid : List Nat := []
  modifiers : List Modifier := []
  args : List Argument := []
  sense : Sense := .ordinary
  action : Nat := 0
  occurrences : Nat := 1
  deriving Repr

def Frame.preverbs (f : Frame) : List Particle :=
  f.modifiers.filterMap fun
    | .upasarga p => some p
    | _ => none

def Frame.transitive (f : Frame) : Bool :=
  f.args.any fun a => a.role == .object

/-- Only the lexical markings used in the fragment of 1.3.72 below.
The yuj entry is yujir yoge (Kāśikā 1.3.64). -/
inductive It where
  | svarita | nya
  deriving DecidableEq, Repr

def mark : Root → Option It
  | .yaj | .pac | .yuj => some .svarita
  | .su | .kr => some .nya
  | _ => none

def forAgent (r : Root) (f : Frame) : Bool :=
  (mark r).isSome && f.beneficiary == f.actor

/-- Eight finite environments, with the two uses of liṅ kept distinct. -/
inductive Lakara where
  | lat | lot | lang | vidhiLing | asirLing | lung | lit | lrt
  deriving DecidableEq, Repr

inductive Following where
  | finite (l : Lakara)
  | san | am
  deriving DecidableEq, Repr

/-- Prospective śit environment for plain śad and mṛ in this sample.
See the Nyāsa on 1.3.60 and the four environments described under 3.1.68
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.68.htm
The vikaraṇa of a derived stem is not adjacent to the original root. -/
def hasSit : Following → Bool
  | .finite .lat | .finite .lot | .finite .lang | .finite .vidhiLing => true
  | _ => false

def lungOrLing : Following → Bool
  | .finite .lung | .finite .vidhiLing | .finite .asirLing => true
  | _ => false

/-- Root conditions available before the next affix.
For jñā, viś and śī the small amount of prior context comes from
1.3.45, 1.3.17 and 1.3.12 as cited under 1.3.58 and 1.3.62.
For īkṣ see the ām example under 1.3.63. The prior ṅ-marking of smiṅ
and div-class līṅ comes from the entries cited at 1.3.68 and 1.3.70.
The śit test is restrictive for mṛ despite its ṅ marker (Kāśikā 1.3.61).
At 1.3.64 only pra and upa of the sūtra are represented, omitting the
vārttika that widens the set of prefixes. -/
def localGround (r : Root) (f : Frame) (next : Following) : Bool :=
  match r with
  | .car =>
    if f.preverbs = [.ud] then f.transitive
    else f.preverbs.contains .sam && f.args.any (fun a => a.form == .third)
  | .da =>
    f.preverbs.contains .sam &&
      f.args.any (fun a => a.form == .third && a.role == .recipient)
  | .yam => f.preverbs == [.upa] && f.sense == .marriage f.actor
  | .jna => !f.transitive
  | .vis => f.preverbs == [.ni]
  | .si | .iks | .smi | .liDiv => true
  | .sad => hasSit next
  | .mr => hasSit next || lungOrLing next
  | .yuj =>
    (f.preverbs == [.pra] || f.preverbs == [.upa]) &&
      !(f.args.any fun a => a.role == .object && a.sacrificialVessel)
  | .ksnu => f.preverbs == [.sam]
  | .bhujRudh => f.sense != .protection
  | _ => false

def base (r : Root) (f : Frame) (next : Following) : Bool :=
  localGround r f next || forAgent r f

/-- 1.3.58 and 1.3.59 limit the additional permission of 1.3.57.
The inherited route is evaluated independently, as in the Nyāsa on 1.3.58
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.58.htm -/
def extraSan (r : Root) (f : Frame) : Bool :=
  match r with
  | .jna => f.preverbs != [.anu]
  | .sru => f.preverbs != [.prati] && f.preverbs != [.ang]
  | .smr | .drs => true
  | _ => false

/-- A comparable non-ṇic use of the same root. The action ID identifies
the underlying action, ignoring withdrawal of the impelling element.
Only agent-located actions or states of the kind in the Kāśikā on 1.3.67
are compared. A missing comparison is represented by none. -/
structure PlainUse where
  action : Nat
  args : List Argument
  deriving Repr

def transfer (old : PlainUse) (f : Frame) : Bool :=
  old.action == f.action &&
    old.args.any (fun a => a.role == .object && a.who == f.actor) &&
    f.args.all (fun a => decide (a.role = .object → a.who = f.actor)) &&
    f.sense != .longingRecollection

/-- Extra conditions on a ṇic stem in 1.3.68–71. The Kāśikā includes
wonder with fear at 68 and carries deception forward by ca at 70.
At 71 the count is of performances of the action. -/
def specialNi (r : Root) (f : Frame) : Bool :=
  match r with
  | .bhi => f.sense == .fear f.actor
  | .smi => f.sense == .wonder f.actor
  | .grdh | .vanc => f.sense == .deception
  | .liDiv | .liKry => [Sense.honour, .humiliation, .deception].contains f.sense
  | .kr => f.modifiers.contains .mithya && decide (2 ≤ f.occurrences)
  | _ => false

inductive Auxiliary where
  | kr | asRoot | bhu
  deriving DecidableEq, Repr

inductive Formation where
  | finite (l : Lakara)
  | san
  | am (aux : Auxiliary)
  | ni (prior : Option PlainUse)
  deriving Repr

/-- For san and auxiliary kṛ, recompute the original root's conditions
at that boundary, with its own prefixes and argument structure.
For ṇic include the independent fruit condition of 1.3.74
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.74.htm -/
def licensed (r : Root) (f : Frame) : Formation → Bool
  | .finite l => base r f (.finite l)
  | .san => base r f .san || extraSan r f
  | .am aux => aux == .kr && base r f .am
  | .ni prior =>
    prior.any (fun old => transfer old f) || specialNi r f || f.beneficiary == f.actor

def choose (r : Root) (f : Frame) (g : Formation) : Pada :=
  if licensed r f g then .atmane else .parasmai

theorem choose_iff (r : Root) (f : Frame) (g : Formation) :
    choose r f g = .atmane ↔ licensed r f g = true := by
  simp [choose]

/-!
## Prefixes and nominal arguments

See the contrast between a heard and an inferred instrumental under
1.3.54, and the intervening pra and the counterexample with pāṇinā under
1.3.55. The condition at 1.3.56 is restricted to marriage involving the
agent, following the Kāśikā and Nyāsa.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.56.htm
-/

-- coverage: 1.3.53 | ud_car_iff | For ud with car, look for an object among analysed arguments, including implicit ones.
theorem ud_car_iff (f : Frame) (l : Lakara) (h : f.preverbs = [.ud]) :
    choose .car f (.finite l) = .atmane ↔ ∃ a ∈ f.args, a.role = .object := by
  simp [choose_iff, licensed, base, localGround, forAgent, mark, h, Frame.transitive]

-- coverage: 1.3.54 | sam_car_iff | Require an overt linked third case with sam and car, independently of transitivity.
theorem sam_car_iff (f : Frame) (l : Lakara) (h : .sam ∈ f.preverbs) :
    choose .car f (.finite l) = .atmane ↔ ∃ a ∈ f.args, a.form = .third := by
  have hn : f.preverbs ≠ [.ud] := by
    intro e
    simp [e] at h
  simp [choose_iff, licensed, base, localGround, forAgent, mark, hn, h]

-- coverage: 1.3.55 | sam_da_iff | Dāṇ requires sam and a single nominal combining third case and the recipient role.
theorem sam_da_iff (f : Frame) (l : Lakara) :
    choose .da f (.finite l) = .atmane ↔
      .sam ∈ f.preverbs ∧ ∃ a ∈ f.args, a.form = .third ∧ a.role = .recipient := by
  simp [choose_iff, licensed, base, localGround, forAgent, mark]

-- coverage: 1.3.56 | upa_yam_iff | In the marriage reading of yam the agent must be the marrying party and upa attached.
theorem upa_yam_iff (f : Frame) (l : Lakara) (party : Nat) :
    choose .yam { f with sense := .marriage party } (.finite l) = .atmane ↔
      f.preverbs = [.upa] ∧ party = f.actor := by
  simp [choose_iff, licensed, base, localGround, forAgent, mark, Frame.preverbs]

theorem case_contrasts :
    let c : Frame := { modifiers := [.upasarga .sam] }
    let instrument : Argument := ⟨1, .instrument, .third, false⟩
    let recipient : Argument := ⟨2, .recipient, .fourth, false⟩
    let d := { c with modifiers := [.upasarga .sam, .upasarga .pra] }
    choose .car { c with args := [instrument] } (.finite .lat) = .atmane ∧
    choose .car { c with args := [{ instrument with form := .implicitArg }] }
      (.finite .lat) = .parasmai ∧
    choose .da { d with args := [instrument, recipient] } (.finite .lat) = .parasmai ∧
    choose .da { d with args := [{ recipient with form := .third }] }
      (.finite .lat) = .atmane := by decide

/-!
## Desideratives and the environment of the root

The Nyāsa on 1.3.58 retains the intransitive route from 1.3.45 via 1.3.62.
The distinction between verbal and relational prati is explicit at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.59.htm
The counterexamples śiśatsati and mumūrṣati at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.62.htm
explain why a plain present form is insufficient to predict a san form.
-/

-- coverage: 1.3.57 | four_desideratives | Compare four unprefixed transitive san stems with the plain present under residual conditions.
theorem four_desideratives (f : Frame) (hp : f.preverbs = [])
    (ho : ∃ a ∈ f.args, a.role = .object) (r : Root)
    (hr : r = .jna ∨ r = .sru ∨ r = .smr ∨ r = .drs) :
    choose r f .san = .atmane ∧ choose r f (.finite .lat) = .parasmai := by
  have ht : f.transitive = true := by simpa [Frame.transitive] using ho
  rcases hr with rfl | rfl | rfl | rfl <;>
    simp [choose, licensed, base, localGround, forAgent, mark, extraSan, hp, ht]

-- coverage: 1.3.58 | anu_jna_iff | The anu exception removes the special san ground, leaving inherited intransitive jñā.
theorem anu_jna_iff (f : Frame) (h : f.preverbs = [.anu]) :
    choose .jna f .san = .atmane ↔ ¬ ∃ a ∈ f.args, a.role = .object := by
  have ht : f.transitive = true ↔ ∃ a ∈ f.args, a.role = .object := by
    simp [Frame.transitive]
  rw [← ht]
  simp [choose_iff, licensed, base, localGround, forAgent, mark, extraSan, h]

-- coverage: 1.3.59 | sru_san_iff | In the single-prefix model, only attached prati and āṅ block the special san use of śru.
theorem sru_san_iff (f : Frame) :
    choose .sru f .san = .atmane ↔ f.preverbs ≠ [.prati] ∧ f.preverbs ≠ [.ang] := by
  simp [choose_iff, licensed, base, localGround, forAgent, mark, extraSan]

theorem prati_readings (f : Frame) :
    choose .sru { f with modifiers := [.upasarga .prati] } .san = .parasmai ∧
    choose .sru { f with modifiers := [.relational .prati] } .san = .atmane ∧
    choose .sru { f with modifiers := [.upasarga .ang] } .san = .parasmai := by
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 1.3.60 | sad_environments | Determine exactly which of eight finite environments give śad its prospective śit.
theorem sad_environments (f : Frame) (l : Lakara) :
    choose .sad f (.finite l) = .atmane ↔
      l = .lat ∨ l = .lot ∨ l = .lang ∨ l = .vidhiLing := by
  cases l <;> simp [choose_iff, licensed, base, localGround, forAgent, mark, hasSit]

-- coverage: 1.3.61 | mr_environments | The mṛ restriction adds luṅ and all liṅ to śit while excluding the sampled perfect and future.
theorem mr_environments (f : Frame) (l : Lakara) :
    choose .mr f (.finite l) = .atmane ↔ l ≠ .lit ∧ l ≠ .lrt := by
  cases l <;>
    simp [choose_iff, licensed, base, localGround, forAgent, mark, hasSit, lungOrLing]

theorem sit_does_not_pass_through_san (f : Frame) :
    choose .sad f (.finite .lat) = .atmane ∧ choose .sad f .san = .parasmai ∧
    choose .mr f (.finite .lat) = .atmane ∧ choose .mr f .san = .parasmai := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Outside the four special desideratives and the two affix-sensitive
roots, the base conditions agree in every sampled finite context. -/
-- coverage: 1.3.62 | san_inherits | Prove pada preservation for single san outside the six listed exceptions across all sampled lakāras.
theorem san_inherits (r : Root) (f : Frame) (l : Lakara)
    (hr : r ∉ [Root.jna, .sru, .smr, .drs, .sad, .mr]) :
    choose r f .san = choose r f (.finite l) := by
  have hs : extraSan r f = false := by
    cases r <;> first | rfl | simp at hr
  have hb : localGround r f .san = localGround r f (.finite l) := by
    cases r <;> first | rfl | simp at hr
  simp [choose, licensed, hs, base, hb]

theorem vis_keeps_ni_condition (f : Frame) :
    choose .vis f .san = .atmane ↔ f.preverbs = [.ni] := by
  rw [san_inherits .vis f .lat (by decide)]
  simp [choose_iff, licensed, base, localGround, forAgent, mark]

/-- Across all sampled roots and finite environments, the two directions
of change have disjoint sources. Every new middle requires a root from
1.3.57, and losing the middle requires one from 1.3.60–61. -/
theorem san_change_scope (r : Root) (f : Frame) (l : Lakara) :
    (choose r f (.finite l) = .parasmai → choose r f .san = .atmane →
      r ∈ [Root.jna, .sru, .smr, .drs]) ∧
    (choose r f (.finite l) = .atmane → choose r f .san = .parasmai →
      r ∈ [Root.sad, .mr]) := by
  constructor
  · intro hp hm
    by_cases h : r ∈ [Root.jna, .sru, .smr, .drs]
    · exact h
    have hx : extraSan r f = false := by
      cases r <;> first | rfl | simp at h
    have hl : localGround r f .san = true → localGround r f (.finite l) = true := by
      cases r <;> first | exact fun t => t | simp [localGround, hasSit, lungOrLing]
    have hs : base r f .san = true := by simpa [choose_iff, licensed, hx] using hm
    have hf : base r f (.finite l) = true := by
      rw [base, Bool.or_eq_true] at hs ⊢
      exact Or.imp hl id hs
    have hm' : choose r f (.finite l) = .atmane := (choose_iff ..).2 hf
    rw [hm'] at hp
    cases hp
  · intro hm hp
    by_cases h : r ∈ [Root.sad, .mr]
    · exact h
    have hl : localGround r f .san = localGround r f (.finite l) := by
      cases r <;> first | rfl | simp at h
    have hf : base r f (.finite l) = true := (choose_iff ..).1 hm
    have hm' : choose r f .san = .atmane := by
      rw [choose_iff, licensed, Bool.or_eq_true]
      left
      simpa only [base, hl] using hf
    rw [hm'] at hp
    cases hp

/-!
## The auxiliary and further lexical conditions

At 1.3.63 the Kāśikā treats the rule both as a prescription and as a
restriction. Compare īkṣāñcakre with īkṣāmāsa, īkṣāmbabhūva and the
agent-benefiting udubjāñcakāra. The test in the liṭ environment below
is a comparison of root conditions only. It does not assert that a
non-periphrastic perfect of the root exists.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.63.htm
-/

-- coverage: 1.3.63 | am_auxiliary_iff | Only auxiliary kṛ reflects the base root's perfect-context choice in a licensed ām construction.
theorem am_auxiliary_iff (r : Root) (f : Frame) (aux : Auxiliary) :
    choose r f (.am aux) = .atmane ↔
      aux = .kr ∧ choose r f (.finite .lit) = .atmane := by
  have h : localGround r f .am = localGround r f (.finite .lit) := by cases r <;> rfl
  simp [choose_iff, licensed, base, h]

theorem am_examples :
    let udubj : Frame := { modifiers := [.upasarga .ud], beneficiary := 0 }
    choose .iks {} (.am .kr) = .atmane ∧
    choose .iks {} (.am .asRoot) = .parasmai ∧
    choose .iks {} (.am .bhu) = .parasmai ∧
    choose .ubj udubj (.am .kr) = .parasmai ∧
    forAgent .kr udubj = true := by decide

-- coverage: 1.3.64 | yuj_iff | Pra and upa with yuj exclude sacrificial vessel objects from this ground, retaining independent 1.3.72.
theorem yuj_iff (f : Frame) (l : Lakara) :
    choose .yuj f (.finite l) = .atmane ↔
      ((f.preverbs = [.pra] ∨ f.preverbs = [.upa]) ∧
        ¬ ∃ a ∈ f.args, a.role = .object ∧ a.sacrificialVessel = true) ∨
      f.beneficiary = f.actor := by
  have hv : f.args.any (fun a => a.role == .object && a.sacrificialVessel) = true ↔
      ∃ a ∈ f.args, a.role = .object ∧ a.sacrificialVessel = true := by simp
  rw [← hv]
  simp [choose_iff, licensed, base, localGround, forAgent, mark]

-- coverage: 1.3.65 | ksnu_iff | Sam with kṣṇu is independent of the argument list, allowing transitive examples.
theorem ksnu_iff (f : Frame) (l : Lakara) (args : List Argument) :
    choose .ksnu { f with args := args } (.finite l) = .atmane ↔ f.preverbs = [.sam] := by
  simp [choose_iff, licensed, base, localGround, forAgent, mark, Frame.preverbs]

-- coverage: 1.3.66 | bhuj_boundary | Exclude protection from rudh-class bhuj and distinguish the tud-class homonym.
theorem bhuj_boundary (f : Frame) (l : Lakara) :
    (choose .bhujRudh f (.finite l) = .atmane ↔ f.sense ≠ .protection) ∧
    choose .bhujTud f (.finite l) = .parasmai := by
  simp [choose, licensed, base, localGround, forAgent, mark]

theorem lexical_contrasts :
    let vessel : Argument := ⟨2, .object, .second, true⟩
    let weapon : Argument := ⟨3, .object, .second, false⟩
    let pra : Frame := { modifiers := [.upasarga .pra], args := [vessel] }
    choose .yuj pra (.finite .lat) = .parasmai ∧
    choose .yuj { pra with args := [weapon] } (.finite .lat) = .atmane ∧
    choose .ksnu { modifiers := [.upasarga .sam], args := [weapon] }
      (.finite .lat) = .atmane ∧
    choose .bhujRudh { sense := .experience } (.finite .lat) = .atmane ∧
    choose .bhujRudh { sense := .protection } (.finite .lat) = .parasmai := by decide

/-!
## The ṇic group

Here hOther isolates the cases where 1.3.74 does not already decide
the question. The proofs for 68–71 take no candidate for the comparison
in 67. For the role change at 67 we compare dṛś and smṛ, require the
same underlying action and disallow an independent new object. Sense
identification and event identity are inputs. The intermediate semantic
derivations discussed by the commentators are outside the model.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.67.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.68.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.70.htm
-/

-- coverage: 1.3.67 | role_transfer_iff | For dṛś and smṛ compare action and argument identities across plain and ṇic frames, excluding ādhyāna.
theorem role_transfer_iff (old : PlainUse) (f : Frame) (hOther : f.beneficiary ≠ f.actor)
    (r : Root) (hr : r = .drs ∨ r = .smr) :
    choose r f (.ni (some old)) = .atmane ↔
      old.action = f.action ∧
      (∃ a ∈ old.args, a.role = .object ∧ a.who = f.actor) ∧
      (∀ a ∈ f.args, a.role = .object → a.who = f.actor) ∧
      f.sense ≠ .longingRecollection := by
  have hrole (a : Argument) :
      (¬a.role = .object ∨ a.who = f.actor) ↔ (a.role = .object → a.who = f.actor) := by
    by_cases ho : a.role = .object <;> simp [ho]
  rcases hr with rfl | rfl <;>
    simp [choose_iff, licensed, Option.any, specialNi, transfer, hOther, and_assoc, hrole]

/-- An actor that was only an instrument fails. So do a different action,
an unrelated new object and the thicket recalled with longing. -/
theorem role_transfer_contrasts :
    let obj : Argument := ⟨5, .object, .second, false⟩
    let before : PlainUse := ⟨7, [obj]⟩
    let after : Frame := { action := 7, actor := 5 }
    choose .drs after (.ni (some before)) = .atmane ∧
    choose .drs { after with actor := 6 } (.ni (some before)) = .parasmai ∧
    choose .drs after (.ni (some ⟨7, [{ obj with role := .instrument }]⟩)) = .parasmai ∧
    choose .drs { after with action := 8 } (.ni (some before)) = .parasmai ∧
    choose .drs { after with args := [{ obj with who := 6 }] }
      (.ni (some before)) = .parasmai ∧
    choose .smr { after with sense := .longingRecollection }
      (.ni (some before)) = .parasmai := by decide

-- coverage: 1.3.68 | causative_source | For bhī and vi-smi compare the source of fear or wonder with the causing agent.
theorem causative_source (f : Frame) (hOther : f.beneficiary ≠ f.actor) (source : Nat) :
    (choose .bhi { f with sense := .fear source } (.ni none) = .atmane ↔
      source = f.actor) ∧
    (choose .smi { f with sense := .wonder source, modifiers := [.upasarga .vi] }
      (.ni none) = .atmane ↔ source = f.actor) := by
  simp [choose_iff, licensed, Option.any, specialNi, hOther]

-- coverage: 1.3.69 | deception_iff | In the other-benefiting ṇic branch of gṛdh and vañc distinguish deception from the other readings.
theorem deception_iff (f : Frame) (hOther : f.beneficiary ≠ f.actor)
    (r : Root) (hr : r = .grdh ∨ r = .vanc) :
    choose r f (.ni none) = .atmane ↔ f.sense = .deception := by
  rcases hr with rfl | rfl <;> simp [choose_iff, licensed, Option.any, specialNi, hOther]

-- coverage: 1.3.70 | li_readings | Both div and krī classes of lī allow honour, humiliation and inherited deception with ṇic.
theorem li_readings (f : Frame) (hOther : f.beneficiary ≠ f.actor)
    (r : Root) (hr : r = .liDiv ∨ r = .liKry) :
    choose r f (.ni none) = .atmane ↔
      f.sense = .honour ∨ f.sense = .humiliation ∨ f.sense = .deception := by
  rcases hr with rfl | rfl <;> simp [choose_iff, licensed, Option.any, specialNi, hOther]

-- coverage: 1.3.71 | repeated_kr_iff | Causative kṛ in the recitation reading needs both linked mithyā and at least two performances.
theorem repeated_kr_iff (f : Frame) (hOther : f.beneficiary ≠ f.actor) :
    choose .kr f (.ni none) = .atmane ↔
      .mithya ∈ f.modifiers ∧ 2 ≤ f.occurrences := by
  simp [choose_iff, licensed, Option.any, specialNi, hOther]

theorem recitation_contrasts :
    let f : Frame := { modifiers := [.mithya], occurrences := 2 }
    choose .kr f (.ni none) = .atmane ∧
    choose .kr f (.finite .lat) = .parasmai ∧
    choose .vac f (.ni none) = .parasmai ∧
    choose .kr { f with occurrences := 1 } (.ni none) = .parasmai ∧
    choose .kr { f with modifiers := [.susthu] } (.ni none) = .parasmai := by decide

/-!
## The agent and the principal fruit

The lexical sample follows the examples for both marks under 1.3.72
and the explicit description of yuj under 1.3.64. The list of people
who receive incidental payment can be varied independently.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.72.htm
-/

theorem forAgent_iff (r : Root) (f : Frame) :
    forAgent r f = true ↔
      (mark r = some .svarita ∨ mark r = some .nya) ∧ f.beneficiary = f.actor := by
  cases h : mark r with
  | none => simp [forAgent, h]
  | some m => cases m <;> simp [forAgent, h]

-- coverage: 1.3.72 | principal_fruit | For yaj, pac, su and kṛ select by the intended beneficiary regardless of incidental payments.
theorem principal_fruit (f : Frame) (l : Lakara) (payments : List Nat)
    (r : Root) (hr : r = .yaj ∨ r = .pac ∨ r = .su ∨ r = .kr) :
    choose r { f with paid := payments } (.finite l) = .atmane ↔
      f.beneficiary = f.actor := by
  rcases hr with rfl | rfl | rfl | rfl <;>
    simp [choose_iff, licensed, base, localGround, forAgent_iff, mark]

theorem priest_and_patron :
    let f : Frame := { actor := 2, beneficiary := 3, paid := [2] }
    choose .yaj f (.finite .lat) = .parasmai ∧
    choose .yaj { f with beneficiary := 2 } (.finite .lat) = .atmane ∧
    choose .su { f with beneficiary := 2 } (.finite .lat) = .atmane ∧
    choose .bhu { f with beneficiary := 2 } (.finite .lat) = .parasmai := by decide

end Panini.Batch.B011
