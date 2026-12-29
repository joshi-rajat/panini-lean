import Panini.Derivation.CaseRealization
import Panini.Derivation.VerbalStem
import Panini.Grammar.Visarga

/-!
# Agreement in a small clause grammar

The lexical frame is fixed. Boys (bāla, ordinary masculine short a)
cook fruit (phala, ordinary neuter short a) for another party. The verb
is transitive pac in the present indicative with no associated pronoun.
IDs 1, 2 and 3 are respectively agent, patient and beneficiary of event 0.
Each noun has its ordinary count reading. Order is agent, patient, verb.
We keep active and passive readings. There is no lexical inference, accent,
free word order, ellipsis, vocative or wider analysis of Sanskrit prose.

First generate the two pause forms and the finite stem with its ending.
Then apply the specific phrase-boundary changes. The optional readings
are the ones in the imported models, not an exhaustive recitation guide.

For pacati and pacyate and the case and agreement contrast see
https://csli-publications.stanford.edu/LFG/LFG-2021/lfg2021-lmr.pdf#page=4 .
On the two nasal operations see https://avg-sanskrit.org/sutras/8-3-23.html
and https://sanskritvidya.com/panini/8/4/59 . The examples are constructed.
-/

namespace Panini.Clause
open Batch B063 Grammar Derivation Integration

structure Reading where
  voice : Roles.Voice
  cooks : Count
  fruit : Count
  deriving Repr, DecidableEq

def size : Count → Nat
  | .sg => 1 | .du => 2 | .pl => 3

def parse (v : Roles.Voice) (a p : Nat) : Option Reading := do
  return ⟨v, ← NumberCase.number? a, ← NumberCase.number? p⟩

theorem rejected (v : Roles.Voice) (a p : Nat) :
    parse v a p = none ↔ a = 0 ∨ p = 0 := by
  have invalid (i : Nat) : NumberCase.number? i = none ↔ i = 0 := by
    match i with
    | 0 | 1 | 2 | _ + 3 => simp [NumberCase.number?, B014.select, B014.column]
  rw [← invalid a, ← invalid p]
  unfold parse
  cases NumberCase.number? a <;> cases NumberCase.number? p <;> simp

def request (r : Reading) : Personal.Request :=
  {verb := .pac (.intended 3), agent := ⟨1, size r.cooks⟩,
   patient := some ⟨2, size r.fruit⟩, role := r.voice.denotes}

def scene : B015.Scene := {participants := [1,2,3], controls := [], objects := [2]}
def actorCase : Roles.Voice → Case
  | .active => .nom | .passive => .instr

def actor (r : Reading) :=
  CaseRealization.generate (Roles.agentRows (Personal.useOf (request r)) 0 1 scene r.voice)
    "bāla" .masc (size r.cooks)
def patient (r : Reading) :=
  CaseRealization.generate
    (Roles.finiteRows (Personal.useOf (request r)) 0 1 r.voice 2 .karman)
    "phala" .neuter (size r.fruit)
def predicate (r : Reading) := VerbalStem.forms .lat (request r)

def actorWord : Roles.Voice → Count → String
  | .active, .sg => "bālaḥ" | .active, .du => "bālau" | .active, .pl => "bālāḥ"
  | .passive, .sg => "bālena" | .passive, .du => "bālābhyām" | .passive, .pl => "bālaiḥ"

def patientWord : Count → String
  | .sg => "phalam" | .du => "phale" | .pl => "phalāni"

def governs (r : Reading) : Count :=
  match r.voice with | .active => r.cooks | .passive => r.fruit

/-- Retain s before the verb's final pause operation. -/
def finite : Roles.Voice → Count → String
  | .active, .sg => "pacati" | .active, .du => "pacatas" | .active, .pl => "pacanti"
  | .passive, .sg => "pacyate" | .passive, .du => "pacyete" | .passive, .pl => "pacyante"

-- coverage: 2.3.18 | actor_exact | The expressed agent of pac is nominative in the active and the unexpressed agent is instrumental in the passive at all three numbers.
-- connects: Panini.Grammar.Personal | Panini.Derivation.CaseRealization | actor_exact | The verb's argument structure together with the control graph selects the case and actual inflection of bāla.
theorem actor_exact (r : Reading) :
    actor r = [((actorCase r.voice, r.cooks), actorWord r.voice r.cooks)] := by
  rcases r with ⟨v,a,p⟩
  cases v <;> cases a <;> rfl

-- coverage: 2.3.2 | patient_exact | Active pac takes accusative phala while a passive finite patient reading selects nominative phala with the same spelling.
-- connects: Panini.Grammar.Roles | Panini.Derivation.CaseRealization | patient_exact | The same finite analysis determines the role and the resulting direct case for the second participant.
theorem patient_exact (r : Reading) :
    patient r = [((NumberCase.directCase r.voice.objectCase, r.fruit), patientWord r.fruit)] := by
  rcases r with ⟨v,a,p⟩
  cases v <;> cases p <;> rfl

-- coverage: 3.4.69 | predicate_exact | Active and passive third-person pac agree in number with different participants over the entire two-noun grid.
-- connects: Panini.Grammar.Roles | Panini.Derivation.VerbalStem | predicate_exact | The same agent or patient decision also controls the actual third-person present verb.
theorem predicate_exact (r : Reading) :
    predicate r = [finite r.voice (governs r)] := by
  rcases r with ⟨v,a,p⟩
  cases v <;> cases a <;> cases p <;> rfl

theorem predicate_iff (r s : Reading) :
    predicate r = predicate s ↔ r.voice = s.voice ∧ governs r = governs s := by
  rw [predicate_exact, predicate_exact, List.cons.injEq, and_iff_left rfl]
  generalize r.voice = v
  generalize s.voice = u
  generalize governs r = i
  generalize governs s = j
  cases v <;> cases u <;> cases i <;> cases j <;> decide

theorem contrast (a p : Count) :
    (patient ⟨.active,a,p⟩).map Prod.snd = (patient ⟨.passive,a,p⟩).map Prod.snd ∧
    patient ⟨.active,a,p⟩ ≠ patient ⟨.passive,a,p⟩ ∧
    predicate ⟨.active,a,p⟩ ≠ predicate ⟨.passive,a,p⟩ := by
  simp [predicate_iff, patient_exact, Roles.Voice.objectCase, NumberCase.directCase]

/-- The left word ends in m and a labial stop follows, either p or ph.
B192 does not consult earlier letters in this case. -/
def mMarks (asp : Bool) : List String :=
  let onset : B192.Phone := .stop .labial (if asp then .tenuisAsp else .tenuis)
  (B192.nasals B192.ordinary [] .labial onset []).flatMap fun x =>
    match x with
    | .anusvara =>
      (B200.parasavarna .anusvara (B200.stop .labial false asp) true).filterMap fun y =>
        match y with
        | .anusvara => some "ṃ"
        | .bare .m => some "m"
        | _ => none
    | _ => []

-- coverage: 8.3.23 | mMarks_eq | Final m before the p of the verb or ph of the patient becomes anusvāra regardless of preceding sounds.
-- coverage: 8.4.59 | mMarks_eq | Both retention and homorganic m are available at either labial onset after the boundary operation.
-- connects: Panini.Batch.B192 | Panini.Batch.B200 | mMarks_eq | The output of the boundary nasal operation is the actual input to the optional assimilation.
theorem mMarks_eq (asp : Bool) (pre post : B192.Sounds) :
    B192.nasals B192.ordinary pre .labial
      (.stop .labial (if asp then .tenuisAsp else .tenuis)) post = [.anusvara] ∧
    mMarks asp = ["ṃ", "m"] := by
  cases asp <;> simp [B192.nasals, B192.ordinary, B192.hal, B192.hOptions] <;> rfl

/-- Apply final pause changes to the finite verb. Only one finite form
in the grid has a final s, preceded by a. -/
def verbAtPause (w : String) : List String :=
  if w.data.getLast? == some 's' then Visarga.pair w "" else [w]

/-- In these words the only variable patient boundary is m + p. -/
def patientBefore (w verb : String) : List String :=
  if !(verb.data.head? == some 'p') then []
  else if w.data.getLast? == some 'm' then (mMarks false).map fun m => String.mk w.data.dropLast ++ m ++ verb
  else [w ++ verb]

/-- Restore the actual pre-pause ending of the agent using its selected
case and number. Its stem contains no trigger for retroflexion. -/
def beforePause (cn : Paradigm.Cell) : List String :=
  (Paradigm.joined .masc cn.1 cn.2).map ("bāl" ++ ·)

def actorBefore (left right : String) : List String :=
  if (right.data.take 2 != ['p','h']) then []
  else if left.data.getLast? == some 's' then
    Visarga.hardForms (String.mk left.data.dropLast) true Visarga.nominal (.stop .labial true) (String.mk (right.data.drop 2))
  else if left.data.getLast? == some 'm' then (mMarks true).map fun m => String.mk left.data.dropLast ++ m ++ right
  else [left ++ right]

def utter (r : Reading) : List String :=
  (actor r).flatMap fun ca =>
  (patient r).flatMap fun cp =>
  (predicate r).flatMap fun verb =>
  (verbAtPause verb).flatMap fun fin =>
  (patientBefore cp.2 fin).flatMap fun vp =>
  (beforePause ca.1).flatMap fun start =>
  actorBefore start vp

def agentVariants : Roles.Voice → Count → List String
  | .active, .sg => ["bālaḥ", "bālaḫ"]
  | .active, .du => ["bālau"]
  | .active, .pl => ["bālāḥ", "bālāḫ"]
  | .passive, .sg => ["bālena"]
  | .passive, .du => ["bālābhyāṃ", "bālābhyām"]
  | .passive, .pl => ["bālaiḥ", "bālaiḫ"]

def fruitVariants : Count → List String
  | .sg => ["phalaṃ", "phalam"]
  | n => [patientWord n]

def finalVerb (v : Roles.Voice) (n : Count) : String :=
  if v = .active ∧ n = .du then "pacataḥ" else finite v n

def spellings (r : Reading) : List String :=
  (fruitVariants r.fruit).flatMap fun p =>
    (agentVariants r.voice r.cooks).map fun a =>
      a ++ p ++ finalVerb r.voice (governs r)

-- coverage: 8.3.37 | utter_exact | Labial breath and visarga alternate before phala precisely in the three agent cells whose underlying suffix ends in s.
-- connects: Panini.Derivation.CaseRealization | Panini.Derivation.VerbalStem | utter_exact | Generate a transitive clause from one reading, using the same participants and voice for the noun cases and the verb.
-- connects: Panini.Grammar.Paradigm | Panini.Grammar.Visarga | utter_exact | The case supplies a pre-pause inflection to the external junction calculation, including the instrumental plural.
-- connects: Panini.Derivation.VerbalStem | Panini.Batch.B192 | utter_exact | Apply the patient boundary operation to the actual onset of each of the six inflected verbs.
theorem utter_exact (r : Reading) : utter r = spellings r := by
  unfold utter
  rw [actor_exact, patient_exact, predicate_exact]
  rcases r with ⟨v,a,p⟩
  cases v <;> cases a <;> cases p <;> rfl

def counts : List Count := [.sg,.du,.pl]
def all : List Reading :=
  ([.active,.passive] : List Roles.Voice).flatMap fun v =>
    counts.flatMap fun a => counts.map fun p => ⟨v,a,p⟩

def analyze (word : String) : List Reading :=
  all.filter fun r => (utter r).contains word

theorem enumerated (r : Reading) : r ∈ all := by
  rcases r with ⟨v,a,p⟩
  cases v <;> cases a <;> cases p <;> decide

theorem mem_analyze (w : String) (r : Reading) : r ∈ analyze w ↔ w ∈ utter r := by
  simp [analyze, enumerated]

/-- Unique output strings in a table imply that filtering the rows by a
generated string retrieves just its source. This argument also applies
when some rows have more than one spelling. -/
private theorem recoverRow {α : Type} (f : α → List String) (rows : List α)
    (h : (rows.flatMap f).Nodup) {r : α} (hr : r ∈ rows) {w : String} (hw : w ∈ f r) :
    rows.filter (fun x => (f x).contains w) = [r] := by
  induction rows with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.flatMap_cons] at h
    obtain ⟨_, tail, sep⟩ := List.pairwise_append.mp h
    rcases List.mem_cons.mp hr with rfl | hm
    · rw [List.filter_cons, if_pos (List.contains_iff_mem.mpr hw)]
      have empty : xs.filter (fun y => (f y).contains w) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro y hy
        obtain ⟨hm, hot⟩ := List.mem_filter.mp hy
        exact sep w hw w (List.mem_flatMap.mpr ⟨y, hm, List.contains_iff_mem.mp hot⟩) rfl
      rw [empty]
    · have no : (f x).contains w ≠ true := by
        intro hh
        exact sep w (List.contains_iff_mem.mp hh) w
          (List.mem_flatMap.mpr ⟨r, hm, hw⟩) rfl
      rw [List.filter_cons, if_neg no]
      exact ih tail hm

set_option maxHeartbeats 1500000 in
private theorem finiteTable :
    all.length = 18 ∧ (all.flatMap spellings).length = 40 ∧
    (all.flatMap spellings).Nodup := by decide +kernel

-- connects: Panini.Derivation.VerbalStem | Panini.Grammar.Visarga | size_and_unique | All 18 combinations yield 40 joined spellings with no repetition across the frame.
theorem size_and_unique :
    all.length = 18 ∧ (all.flatMap utter).length = 40 ∧ (all.flatMap utter).Nodup := by
  rw [show utter = spellings from funext utter_exact]
  exact finiteTable

-- connects: Panini.Derivation.CaseRealization | Panini.Derivation.VerbalStem | inverse | Every admitted joined spelling uniquely recovers voice and the two grammatical numbers, within this frame.
theorem inverse {r : Reading} {w : String} (hw : w ∈ utter r) : analyze w = [r] :=
  recoverRow utter all size_and_unique.2.2 (enumerated r) hw

theorem wrong_agreement :
    analyze "bālaḥphalānipacyate" = [] ∧
    analyze "bālenaphalānipacyate" = [] ∧
    analyze "bālaḥphalānipacanti" = [] := by
  rw [analyze, analyze, analyze, show utter = spellings from funext utter_exact]
  decide +kernel

theorem illustrations :
    analyze "bālaḥphalaṃpacati" = [⟨.active,.sg,.sg⟩] ∧
    analyze "bālaḫphalampacati" = [⟨.active,.sg,.sg⟩] ∧
    analyze "bālenaphalānipacyante" = [⟨.passive,.sg,.pl⟩] := by
  refine ⟨inverse ?_, inverse ?_, inverse ?_⟩ <;> rw [utter_exact] <;> decide

end Panini.Clause
