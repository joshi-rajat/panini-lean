import Panini.Batch.B015
import Panini.Batch.B024
import Panini.Batch.B027
import Panini.Batch.B033
import Panini.Batch.B048
import Panini.Batch.B049
import Panini.Batch.B050
import Panini.Grammar.Paradigm

/-!
# Purposive complements, two dative constructions and future agent nouns

An event has a token index, a proposed agent, a local participant graph
and a nonempty forecast in B049's units. We ask about an independently
acting participant in an ordinary active construction. Object indices are
supplied kāraka analyses. The two purposive examples are pac 'cook' with
odana, and pra-ci 'gather' with phala. We assume a common agent in the
purposive paraphrases and no competing purpose construction. The governor
identifies its intended event, independently of the participants' identities.

The spelling calculation covers one action noun from each relevant
ghañ or ac branch, in the masculine singular. Pāka is a supplied lexical
stem. For pra-ci, B049 supplies the background ac, B050 the special ghañ
and both spellings. The weak alternative in the two negative controls
follows the Kāśikā's examples of distant picking and theft. We do not
predict the full set of possible action nouns, valency, or external sandhi.

Kāśikā on selection of the readings, including restrictions inherited by
the action noun, and on the contrast between the two datives
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.10.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.11.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.12.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.40.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.14.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.15.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.70.htm
-/

namespace Panini.Derivation.Purpose

open Panini.Batch Panini.Grammar

structure Event where
  id : Nat
  actor : Nat
  scene : B015.Scene
  forecast : B049.Forecast
  lastToday : Nat

inductive Goal where
  | cook
  | pick (near theft : Bool)
  deriving DecidableEq, Repr

def Goal.base : Goal → B049.Base
  | .cook => ⟨.pac, none⟩
  | .pick .. => ⟨.ci, some .pra⟩

def active (e : Event) : Bool := B015.baseAgent e.scene e.actor == some .kartr

def future (e : Event) : Bool := B049.beyond e.forecast 0

def Intended (e : Event) (g : B049.Governor) : Prop :=
  (e.actor ∈ e.scene.participants ∧ ∀ y, (y, e.actor) ∉ e.scene.controls) ∧
  (∀ d ∈ B049.delays e.forecast, 0 < d) ∧ g = .activity (some e.id)

def admits (e : Event) (g : B049.Governor) : Bool :=
  active e && future e && g == .activity (some e.id)

-- coverage: 1.4.54 | admits_iff | The shared purposive reading here requires the proposed participant to act independently.
-- connects: Panini.Batch.B015 | Panini.Batch.B049 | admits_iff | A single event supplies the independence check, forecast and goal of the governing activity.
theorem admits_iff (e : Event) (g : B049.Governor) :
    admits e g = true ↔ Intended e g := by
  simp [admits, active, future, Intended, B015.independent_agent, B049.beyond_iff, and_assoc]

/-- An object proposed as upapada must itself belong to the goal event.
For the other constructions use the free, unincorporated branch. -/
def frame (e : Event) (g : B049.Governor) (a : Goal) (obj : Option Nat) : B049.Link :=
  ⟨g, e.id, obj.map (fun _ => .object), a.base⟩

def proposals (e : Event) (g : B049.Governor) (a : Goal) (obj : Option Nat) :
    List B049.Reading :=
  if active e ∧ (obj.all fun x => x ∈ e.scene.objects) then
    B049.clause e.forecast e.lastToday (frame e g a obj)
  else []

-- coverage: 3.3.10 | free_eq | In this controlled fragment tumun and ṇvul come together on the free purposive branch.
-- coverage: 3.3.11 | free_eq | The intended action uses the goal root's ordinary unmeasured bhāva affix before later lexical overrides.
-- connects: Panini.Batch.B015 | Panini.Batch.B049 | free_eq | Separates plain future readings from goal-dependent alternatives on the same active analysis.
theorem free_eq (e : Event) (g : B049.Governor) (a : Goal) :
    proposals e g a none =
      (if active e && future e then [B049.Reading.finite (B049.regular e.forecast e.lastToday)]
       else []) ++
      (if admits e g then [.tumun, .agent .nvul, .bhava (B049.actionSuffix a.base none)]
       else []) := by
  unfold proposals
  cases ha : active e <;> cases hf : B049.beyond e.forecast 0 <;>
    simp [B049.clause, B049.finite, frame, B049.purposeAgent, admits, future, ha, hf]

-- coverage: 3.3.12 | object_agent | Only a linked object used as upapada allows aṇ on this agent branch, displacing ṇvul.
-- connects: Panini.Batch.B015 | Panini.Batch.B049 | object_agent | The object proposed for the agent compound must be on the same event's list.
theorem object_agent (e : Event) (g : B049.Governor) (a : Goal) (x : Nat) :
    (.agent .an ∈ proposals e g a (some x) ↔ Intended e g ∧ x ∈ e.scene.objects) ∧
    .agent .nvul ∉ proposals e g a (some x) := by
  rw [← admits_iff]
  by_cases ha : active e = true <;> by_cases hx : x ∈ e.scene.objects <;>
    by_cases hf : B049.beyond e.forecast 0 = true <;> by_cases hg : g = .activity (some e.id) <;>
    simp [proposals, frame, B049.clause, B049.purposeAgent, admits, future, ha, hx, hf, hg]

theorem infinitive_iff (e : Event) (g : B049.Governor) (a : Goal) :
    .tumun ∈ proposals e g a none ↔ Intended e g := by
  rw [free_eq, ← admits_iff]
  split <;> split <;> simp_all

/-! ## Dative of the goal action -/

/-- The only SLP1 letter needing conversion on the two pra-ci paths is A. -/
def spell (s : String) := String.mk (s.toList.map fun c => if c = 'A' then 'ā' else c)

def noun : Goal → B049.Reading → Option (B049.Nominal × String)
  | .cook, .bhava .ghan => some (.ghan, "pāka")
  | .pick near theft, .bhava .ac =>
    match B050.stem .pra .ci (.picking near theft) with
    | some s => some (.ghan, spell s)
    | none => some (.ac, spell (B050.weak .pra .ci))
  | _, _ => none

/-- Check the noun's own token against the intended event, and use the
co-licensed infinitive to test tumartha. Both tests precede inflection. -/
def dative (e : Event) (g : B049.Governor) (a : Goal) (token : Nat) :
    List (B049.Nominal × String) :=
  let rs := proposals e g a none
  let ns := rs.filterMap (noun a)
  let cases := B024.govern (.derivative (!ns.isEmpty) (rs.contains .tumun)) e.id token
  if .dat ∈ cases then
    ns.flatMap fun n =>
      ((Paradigm.derive? n.2 .masc .dat 1).getD []).map fun w => (n.1, w)
  else []

def expected : Goal → B049.Nominal × String
  | .cook => (.ghan, "pākāya")
  | .pick true false => (.ghan, "pracāyāya")
  | .pick .. => (.ac, "pracayāya")

-- coverage: 3.3.40 | picking | Only within reach without theft gives ghañ and a long vowel in the action noun used for this purpose.
-- connects: Panini.Batch.B049 | Panini.Batch.B050 | picking | Pra-ci's short-i default is superseded by the hand-picking restriction on the same action.
theorem picking (near theft : Bool) :
    let a := Goal.pick near theft
    noun a (.bhava (B049.actionSuffix a.base none)) =
      if near ∧ ¬theft then some (.ghan, "pracāya") else some (.ac, "pracaya") := by
  cases near <;> cases theft <;> decide

private theorem inflect (a : Goal) :
    let ns := [B049.Reading.tumun, .agent .nvul,
      .bhava (B049.actionSuffix a.base none)].filterMap (noun a)
    ns.isEmpty = false ∧
    (ns.flatMap fun n =>
      ((Paradigm.derive? n.2 .masc .dat 1).getD []).map fun w => (n.1, w)) = [expected a] := by
  cases a with
  | cook => decide
  | pick n t => cases n <;> cases t <;> decide

-- coverage: 2.3.15 | dative_eq | The action noun must have infinitival purpose and designate this goal token to receive the dative.
-- connects: Panini.Batch.B024 | Panini.Batch.B049 | dative_eq | The purpose test uses the actually licensed infinitive and action noun from a single event.
-- connects: Panini.Batch.B050 | Panini.Grammar.Paradigm | dative_eq | The hand-picking rule feeds the masculine dative and distinguishes pracāyāya from pracayāya.
theorem dative_eq (e : Event) (g : B049.Governor) (a : Goal) (token : Nat) :
    dative e g a token =
      if admits e g ∧ e.id = token then [expected a] else [] := by
  unfold dative
  rw [free_eq]
  have hf (k : B049.Lakara) (rs : List B049.Reading) :
      (.finite k :: rs).filterMap (noun a) = rs.filterMap (noun a) := by
    cases a <;> rfl
  obtain ⟨hn, hi⟩ := inflect a
  split <;> cases ha : admits e g <;>
    simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append, hf,
      B024.action_noun_iff, hn, hi] <;> simp

/-!
## The case of the object

The object here is a free nominal, with no competing expression of
its role. Compare the object of future gamin under 3.3.3 with the
object of a purpose-specific ṇvul. Both affixes fall within 2.3.70.
The motion use is a separate analysis of an event, with a supplied
destination object such as grāma. No purposive governor is needed there.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.3.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.65.htm
-/

def krtCase (e : Event) (h : B027.Head) : List B063.Case :=
  (B027.markKrt h ⟨e.id, .object⟩ []).filterMap fun c =>
    match c with
    | .gen => some .gen
    | .acc => some .acc
    | _ => none

def motion (e : Event) (x : Nat) : List (String × B063.Case) :=
  if active e ∧ x ∈ e.scene.objects then
    let t : B048.Time := if future e then .future else .present
    (B048.unadiForms t "" "gam" false).flatMap fun (suffix, stem) =>
      if suffix = .ini then (krtCase e (.inSuffix .future)).map (stem, ·) else []
  else []

-- coverage: 3.3.3 | motion_iff | Bare gam yields future gamin even for a later day, with its object left free.
-- connects: Panini.Batch.B048 | Panini.Batch.B027 | motion_iff | The ini derivation of gamin feeds the ban on the kāraka genitive.
-- connects: Panini.Batch.B048 | Panini.Batch.B049 | motion_iff | Every possible delay must be positive to use the future ini branch.
theorem motion_iff (e : Event) (x : Nat) (s : String) (c : B063.Case) :
    (s, c) ∈ motion e x ↔
      active e ∧ x ∈ e.scene.objects ∧ (∀ d ∈ B049.delays e.forecast, 0 < d) ∧
      s = "gamin" ∧ c = .acc := by
  have present : B048.unadiForms .present "" "gam" false = [] := by decide
  have later : B048.unadiForms .future "" "gam" false = [(.ini, "gamin")] := by decide
  have acc : krtCase e (.inSuffix .future) = [.acc] := rfl
  rw [← B049.beyond_iff]
  unfold motion future
  cases h : B049.beyond e.forecast 0 <;> by_cases ha : active e = true <;>
    by_cases hx : x ∈ e.scene.objects <;> simp [ha, hx, present, later, acc]

inductive Form where
  | infinitive | ellipsis | agentNoun | actionNoun
  deriving DecidableEq, Repr

def Form.objectCase : Form → B063.Case
  | .infinitive | .agentNoun => .acc
  | .ellipsis => .dat
  | .actionNoun => .gen

def byVerb (e : Event) (x : Nat) (overt : Bool) : List B063.Case :=
  (B024.assign [] ⟨e.id, x, .karman⟩ (.subordinate true overt)).filterMap fun c =>
    match c with
    | .acc => some .acc
    | .dat => some .dat
    | _ => none

def objectCases (e : Event) (g : B049.Governor) (a : Goal) (x : Nat) (r : Form) :
    List B063.Case :=
  if x ∈ e.scene.objects then
    let rs := proposals e g a none
    match r with
    | .infinitive | .ellipsis =>
      if .tumun ∈ rs then byVerb e x (r == .infinitive) else []
    | .agentNoun => if .agent .nvul ∈ rs then krtCase e (.aka true) else []
    | .actionNoun => if (dative e g a e.id).isEmpty then [] else krtCase e .action
  else []

theorem nvul_iff (e : Event) (g : B049.Governor) (a : Goal) :
    .agent .nvul ∈ proposals e g a none ↔ Intended e g := by
  rw [free_eq, ← admits_iff]
  split <;> split <;> simp_all

-- coverage: 2.3.14 | object_cases | An unexpressed object of the intended goal gets dative only in the elliptical verb construction among these four analyses.
-- coverage: 2.3.65 | object_cases | The free object of the action noun receives genitive, independently of the dative on that noun.
-- connects: Panini.Batch.B024 | Panini.Batch.B027 | object_cases | Separates the case on an overt or elided infinitive's object from the two kṛt analyses.
-- connects: Panini.Batch.B049 | Panini.Batch.B027 | object_cases | The future-purpose source of ṇvul determines the accusative restriction.
theorem object_cases (e : Event) (g : B049.Governor) (a : Goal) (x : Nat) (r : Form) :
    objectCases e g a x r =
      if admits e g ∧ x ∈ e.scene.objects then [r.objectCase] else [] := by
  cases r <;> by_cases hx : x ∈ e.scene.objects <;> cases h : admits e g <;>
    simp [objectCases, hx, infinitive_iff, nvul_iff, ← admits_iff, dative_eq, h] <;> rfl

/-- Compare alternative lexical analyses with the same participant graph
and forecast. The additional purpose restriction belongs to ṇvul. -/
-- coverage: 2.3.70 | agent_comparison | Future ini and future-purpose ṇvul both leave a free object in the accusative.
-- connects: Panini.Batch.B048 | Panini.Batch.B049 | agent_comparison | For matched objects, the purposive agent case requires the conditions for future gamin plus the governor's intention.
theorem agent_comparison (e : Event) (g : B049.Governor) (a : Goal) (x : Nat) :
    .acc ∈ objectCases e g a x .agentNoun ↔
      ("gamin", .acc) ∈ motion e x ∧ g = .activity (some e.id) := by
  rw [object_cases, motion_iff]
  simp [Form.objectCase, admits, future, B049.beyond_iff, and_assoc, and_left_comm, and_comm]

/-! ## Reading back the object form

Observe just the singular object word. The four constructions refer
to the same object, in a fixed lexical interpretation. Accusative and
dative forms here are isolated spellings before external sandhi.
-/

def patient : Goal → String × Paradigm.Gender
  | .cook => ("odana", .masc)
  | .pick .. => ("phala", .neuter)

def words (e : Event) (g : B049.Governor) (a : Goal) (x : Nat) (r : Form) : List String :=
  (objectCases e g a x r).flatMap fun c =>
    (Paradigm.derive? (patient a).1 (patient a).2 c 1).getD []

def observed : Goal → Form → String
  | .cook, .actionNoun => "odanasya"
  | .cook, .ellipsis => "odanāya"
  | .cook, _ => "odanam"
  | .pick .., .actionNoun => "phalasya"
  | .pick .., .ellipsis => "phalāya"
  | .pick .., _ => "phalam"

-- connects: Panini.Batch.B024 | Panini.Grammar.Paradigm | word_iff | The object of the overt infinitive and of its elliptical counterpart inflect in distinct singular cells.
-- connects: Panini.Batch.B027 | Panini.Grammar.Paradigm | word_iff | Agentive and action-denoting derivatives produce different forms of the same free object.
theorem word_iff (e : Event) (g : B049.Governor) (a : Goal) (x : Nat) (r : Form)
    (w : String) :
    w ∈ words e g a x r ↔ Intended e g ∧ x ∈ e.scene.objects ∧ w = observed a r := by
  have inflected :
      Paradigm.derive? (patient a).1 (patient a).2 r.objectCase 1 =
        some [observed a r] := by
    cases a <;> cases r <;> rfl
  rw [words, object_cases, ← admits_iff]
  by_cases ha : admits e g = true <;> by_cases hx : x ∈ e.scene.objects <;>
    simp [ha, hx, inflected]

def analyze (e : Event) (g : B049.Governor) (a : Goal) (x : Nat) (w : String) : List Form :=
  [Form.infinitive, .ellipsis, .agentNoun, .actionNoun].filter fun r =>
    decide (w ∈ words e g a x r)

theorem analyze_iff (e : Event) (g : B049.Governor) (a : Goal) (x : Nat)
    (w : String) (r : Form) :
    r ∈ analyze e g a x w ↔ Intended e g ∧ x ∈ e.scene.objects ∧ w = observed a r := by
  rw [analyze, List.mem_filter, decide_eq_true_eq, word_iff]
  exact and_iff_right (by cases r <;> decide)

theorem ambiguity_iff (e : Event) (g : B049.Governor) (a : Goal) (x : Nat)
    (w : String) (r s : Form) (hne : r ≠ s) :
    (r ∈ analyze e g a x w ∧ s ∈ analyze e g a x w) ↔
      Intended e g ∧ x ∈ e.scene.objects ∧ w = observed a .infinitive ∧
        ((r = .infinitive ∧ s = .agentNoun) ∨ (r = .agentNoun ∧ s = .infinitive)) := by
  have collision : r ≠ s → observed a r = observed a s →
      (r = .infinitive ∧ s = .agentNoun) ∨ (r = .agentNoun ∧ s = .infinitive) := by
    cases a <;> cases r <;> cases s <;> simp [observed]
  have eq : observed a .agentNoun = observed a .infinitive := by cases a <;> rfl
  rw [analyze_iff, analyze_iff]
  constructor
  · rintro ⟨⟨hi, hx, hr⟩, _, _, hs⟩
    have hp := collision hne (hr.symm.trans hs)
    refine ⟨hi, hx, ?_, hp⟩
    rcases hp with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact hr
    · exact hs
  · rintro ⟨hi, hx, hw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp [hi, hx, eq, hw]

theorem hand_picking_iff (e : Event) (g : B049.Governor) (n t : Bool) (token : Nat) :
    (.ghan, "pracāyāya") ∈ dative e g (.pick n t) token ↔
      Intended e g ∧ e.id = token ∧ n = true ∧ t = false := by
  rw [dative_eq, ← admits_iff]
  cases n <;> cases t <;> simp [expected, and_assoc]

/-!
## Finite alternative

We retain the operation on the verbal root before attaching any preverb,
personal ending or sound changes. The time unit is half a muhūrta as in
B049. Exclude special discourse cues and lamentation. An uncertain
forecast allowing both today and tomorrow remains in the lṛṭ branch.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.33.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.13.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.15.htm
-/

def root : Goal → B033.Stem
  | .cook => B033.root "pac"
  | .pick .. => B033.root "ci"

def finiteStems (e : Event) (g : B049.Governor) (a : Goal) : List B033.Stem :=
  (proposals e g a none).filterMap fun r =>
    match r with
    | .finite .lrt => B033.future (root a) .lfT
    | .finite .lut => B033.future (root a) .luT
    | _ => none

-- coverage: 3.1.33 | finite_eq | The finite selection feeds sya after lṛṭ or tāsi after luṭ on the root of the chosen goal.
-- coverage: 3.3.13 | finite_eq | The ordinary future remains available whether or not the governor intends this event.
-- coverage: 3.3.15 | finite_eq | Luṭ excludes all same-day alternatives, including the endpoint, in the plain forecast reading.
-- connects: Panini.Batch.B049 | Panini.Batch.B033 | finite_eq | The event's time range decides the verbal operation at a finite branch of the same proposal list.
theorem finite_eq (e : Event) (g : B049.Governor) (a : Goal) :
    finiteStems e g a =
      if active e && future e then
        [.add (root a) (if B049.beyond e.forecast e.lastToday then .tAsi else .sya)]
      else [] := by
  rw [finiteStems, free_eq]
  have lrt : B033.future (root a) .lfT = some (.add (root a) .sya) := by cases a <;> rfl
  have lut : B033.future (root a) .luT = some (.add (root a) .tAsi) := by cases a <;> rfl
  split <;> cases hg : admits e g <;> cases ht : B049.beyond e.forecast e.lastToday <;>
    simp [B049.regular, ht, lrt, lut]

private def exampleEvent : Event :=
  { id := 8, actor := 4, scene := {participants := [4, 9], controls := [(4, 9)], objects := [9]},
    forecast := ⟨2, [7]⟩, lastToday := 2 }

private def aim : B049.Governor := .activity (some 8)

example : dative exampleEvent aim .cook 8 = [(.ghan, "pākāya")] ∧
    dative exampleEvent aim (.pick true false) 8 = [(.ghan, "pracāyāya")] ∧
    dative exampleEvent aim (.pick false false) 8 = [(.ac, "pracayāya")] ∧
    dative exampleEvent aim (.pick true true) 8 = [(.ac, "pracayāya")] ∧
    dative exampleEvent aim .cook 9 = [] := by decide

example : analyze exampleEvent aim .cook 9 "odanam" = [.infinitive, .agentNoun] ∧
    analyze exampleEvent aim .cook 9 "odanāya" = [.ellipsis] ∧
    analyze exampleEvent aim .cook 9 "odanasya" = [.actionNoun] ∧
    analyze exampleEvent aim .cook 10 "odanam" = [] ∧
    analyze exampleEvent (.thing (some 8)) .cook 9 "odanam" = [] := by decide

example : let later := {exampleEvent with forecast := ⟨3, [7]⟩}
    let wrong := B049.Governor.activity (some 9)
    finiteStems exampleEvent aim .cook = [.add (B033.root "pac") .sya] ∧
    finiteStems later wrong .cook = [.add (B033.root "pac") .tAsi] ∧
    motion later 9 = [("gamin", .acc)] ∧ dative later wrong .cook 8 = [] ∧
    proposals {exampleEvent with actor := 9} aim .cook none = [] ∧
    proposals {exampleEvent with forecast := ⟨3, [0]⟩} aim .cook none = [] := by decide

end Panini.Derivation.Purpose
