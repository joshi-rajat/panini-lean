import Panini.Batch.B023
import Panini.Batch.B036
import Panini.Batch.B039
import Panini.Batch.B040
import Panini.Batch.B041
import Panini.Batch.B043

/-!
# From a patient of unprefixed kṛ to a required upapada compound

One query concerns an analysed event and one putative nominal participant.
The event identifier supplies the dependency. In this fragment a participant
belongs to one event only. Its role, surface case and conventional suitability
are supplied. The lexical tests use exact normalized IAST stems. There is
no inference from a string, suffix extension by tadantavidhi, designation
reading of śam, internal sandhi beyond the imported spellings, or inflection.

The agentive window combines 3.2.1, the object branches of 3.2.20–24
and the six exact objects of 3.2.43–44. The Nyāsa on 43 overrides aṇ
and even the semantic ṭa. The Kāśikā on 44 explicitly retains aṇ beside
khac and excludes ṭa. The separate past-event query asks just for what
3.2.89 licenses. Its silence leaves other paths such as 3.2.76 open.

References for the construction and competition
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.92.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.2.19.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.30.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.2.1.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.2.20.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.2.21.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.22.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.23.htm
https://ashtadhyayi.github.io/suutra/3.2/3.2.24/
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.2.43.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.2.44.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.89.htm
-/

namespace Panini.Derivation.Upapada

open Batch

structure Reading where
  sense : B040.Reading := .ordinary
  agent : B040.Agent := .other
  wages : Bool := false
  deriving DecidableEq

def Reading.context (r : Reading) : B040.Context :=
  {reading := r.sense, agent := r.agent, forWages := r.wages}

inductive Window where
  | maker (reading : Reading)
  | pastRule (time : B043.Time)
  deriving DecidableEq

inductive PredicateForm where
  | derived | finite
  deriving DecidableEq, Repr

structure Query where
  event : Nat
  window : Window
  predicateForm : PredicateForm := .derived
  deriving DecidableEq

structure Participant where
  event : Nat
  nominal : B039.Nominal
  surfaceCase : B036.CaseForm
  deriving DecidableEq, Repr

def lemmaOf : B039.Nominal → String
  | .object w _ | .place w | .instrument w => w

def roleOf : B039.Nominal → B036.Role
  | .object .. => .patient
  | .place .. => .location
  | .instrument .. => .tool

/-- B036.upapadas treats the word field as an opaque token. We keep
IAST here and never feed it to B036's SLP1 sound tests. -/
def argument (p : Participant) : B036.Argument :=
  ⟨(lemmaOf p.nominal).toList, roleOf p.nominal, p.surfaceCase⟩

def site : Window → Nat
  | .maker _ => B036.Affix.an.origin
  | .pastRule _ => 32089

def identifies (q : Query) (p : Participant) : Bool :=
  q.event == p.event &&
    (B036.upapadas (site q.window) .locative .patient [argument p]).contains (argument p)

-- coverage: 3.1.92 | identifies_iff | The rule's locative selects an object of this event regardless of its supplied paraphrase case.
theorem identifies_iff (q : Query) (p : Participant) :
    identifies q p = true ↔
      q.event = p.event ∧ ∃ w k, p.nominal = .object w k := by
  have h : B036.underDhato (site q.window) = true := by cases q.window <;> rfl
  rw [identifies, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, B036.upapada_iff]
  cases hn : p.nominal <;> simp [h, argument, hn, roleOf]

-- coverage: 3.2.1 | default_agreement | All three object kinds pass the general aṇ gate for unprefixed kṛ. Instruments and locations fail.
-- connects: Panini.Batch.B036 | Panini.Batch.B039 | default_agreement | The patient selected by the rule's locative is exactly a linked nominal licensing the initial aṇ proposal.
theorem default_agreement (q : Query) (p : Participant) :
    identifies q p = true ↔ q.event = p.event ∧
      B039.compound (.transitive .kr) [] (some p.nominal) {} = some .an := by
  rw [identifies_iff, B039.defaultAn .kr (by decide)]
  simp

/-- Preserve the source of aṇ. The explicit second choice of 3.2.44
can survive even where the earlier window would have offered ṭa. -/
inductive Choice where
  | defaultAn | ta | ac | inAff | khac | pairedAn | kvip
  deriving DecidableEq, Repr

def Choice.ending : Choice → String
  | .defaultAn | .pairedAn => "aṇ"
  | .ta => "ṭa"
  | .ac => "ac"
  | .inAff => "in"
  | .khac => "khac"
  | .kvip => "kvip"

/-- Underlying right member. First-member phonology is kept separate. -/
def Choice.member : Choice → String
  | .defaultAn | .pairedAn => "kāra"
  | .ta | .ac | .khac => "kara"
  | .inAff => "kari"
  | .kvip => B043.kvipMember .kr

structure Offer where
  choice : Choice
  stem : Option String
  deriving DecidableEq, Repr

/-- A missing spelling is still a valid selection. B040.stem deliberately
realizes a smaller vocabulary than B040.select. -/
def early (r : Reading) (w : String) : List Offer :=
  let spelling := B040.stem .kr w r.context
  match B040.select .kr w r.context with
  | some .an => [⟨.defaultAn, spelling⟩]
  | some .ta => [⟨.ta, spelling⟩]
  | some .ac => [⟨.ac, spelling⟩]
  | some .inAff => [⟨.inAff, spelling⟩]
  | _ => []

def later (w : String) : List Offer :=
  (B041.derive w .kr .object .bare).filterMap fun
    | (.khac, s) => some ⟨.khac, some s⟩
    | (.an, s) => some ⟨.pairedAn, some s⟩
    | _ => none

/-- B043 accepts the first member in compound form, B040 the lemma. -/
def prior (w : String) : String := if w = "karman" then "karma" else w

def offers (window : Window) (w : String) : List Offer :=
  match window with
  | .maker r =>
    match later w with
    | [] => early r w
    | xs => xs
  | .pastRule t =>
    match B043.pastOffer t .bhasa .neutral .kr (.nominal (prior w) .object .particular) with
    | .selected .kvip s => [⟨.kvip, some s⟩]
    | _ => []

/-! ### Compound formation and preservation of analyses -/

def head : PredicateForm → B023.Head
  | .finite => .finite
  | .derived => .declinableKrt

structure Compound where
  participant : Participant
  window : Window
  offer : Offer
  members : B023.Pair
  kind : B023.Kind
  force : B023.Force
  deriving DecidableEq

/-- A declinable kṛt proposal is passed to B023 before any outside
inflection. The nominatively cited upapada is the subordinate. -/
def assemble (q : Query) (p : Participant) (kf : B023.Kind × B023.Force)
    (o : Offer) : Compound :=
  ⟨p, q.window, o, B023.dependentOrder o.choice.member (lemmaOf p.nominal) .right,
   kf.1, kf.2⟩

def generate (q : Query) (p : Participant) : List Compound :=
  if identifies q p then
    match B023.analyze (.upapada (head q.predicateForm)) with
    | some kf => (offers q.window (lemmaOf p.nominal)).map (assemble q p kf)
    | none => []
  else []

def search (q : Query) (ps : List Participant) : List Compound :=
  ps.flatMap (generate q)

def eligible (q : Query) (p : Participant) : Prop :=
  q.event = p.event ∧ roleOf p.nominal = .patient ∧ q.predicateForm = .derived

instance (q : Query) (p : Participant) : Decidable (eligible q p) := by
  unfold eligible; infer_instance

/-- The specification keeps the underlying pair, including the original
lexical entry for the first member, apart from the optional whole spelling. -/
def required (q : Query) (p : Participant) (o : Offer) : Compound :=
  ⟨p, q.window, o, (lemmaOf p.nominal, o.choice.member), .tatpurusa, .required⟩

-- coverage: 2.2.30 | order | For each of the seven represented technical choices the subordinate is first despite the head-first presentation.
theorem order (q : Query) (p : Participant) :
    assemble q p (.tatpurusa, .required) = required q p := by
  funext o
  have h : (lemmaOf p.nominal, o.choice.member) ≠ ("danta", "rājan") := by
    intro he
    have eq : o.choice.member = "rājan" := congrArg Prod.snd he
    cases hx : o.choice <;> rw [hx] at eq <;> revert eq <;> decide
  unfold assemble
  rw [(B023.subordinate_first _ _ h).2]
  rfl

-- coverage: 2.2.19 | generate_eq | Every selected declinable kṛt for a linked object becomes a required tatpuruṣa. The finite counterpart produces none.
-- connects: Panini.Batch.B036 | Panini.Batch.B023 | generate_eq | The locative role filter feeds precisely the eligible participants to the force and order calculation.
theorem generate_eq (q : Query) (p : Participant) :
    generate q p = if eligible q p then
      (offers q.window (lemmaOf p.nominal)).map (required q p) else [] := by
  have hid : identifies q p = true ↔ q.event = p.event ∧ roleOf p.nominal = .patient := by
    rw [identifies_iff]
    cases p.nominal <;> simp [roleOf]
  cases hp : q.predicateForm <;>
    simp [generate, eligible, hp, head, B023.upapada_boundary, order, ← hid]

theorem search_iff (q : Query) (ps : List Participant) (x : Compound) :
    x ∈ search q ps ↔ x.participant ∈ ps ∧ eligible q x.participant ∧
      x.offer ∈ offers q.window (lemmaOf x.participant.nominal) ∧
      x = required q x.participant x.offer := by
  rw [search, List.mem_flatMap]
  constructor
  · rintro ⟨p, hp, h⟩
    rw [generate_eq] at h
    split at h
    · rename_i ok
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp h
      exact ⟨hp, ok, ho, rfl⟩
    · contradiction
  · rintro ⟨hp, ok, ho, he⟩
    refine ⟨x.participant, hp, ?_⟩
    rw [generate_eq, if_pos ok]
    exact List.mem_map.mpr ⟨x.offer, ho, he.symm⟩

/-- Erasing just the compound annotation recovers the entire ordered
list, so two distinct affix alternatives cannot have been merged. -/
theorem recover (q : Query) (p : Participant) (h : eligible q p) :
    (generate q p).map Compound.offer = offers q.window (lemmaOf p.nominal) := by
  simp [generate_eq, h, List.map_map, Function.comp_def, required]

theorem ineligible (q : Query) (p : Participant) (h : ¬eligible q p) :
    generate q p = [] := by rw [generate_eq, if_neg h]

/-! ### An explanation independent of the three selectors

The reasons below choose a sufficient explanation in the order shown.
If several positive grounds for ṭa hold, we do not claim uniqueness of
the ground. B040's readings of the supplementary conditions are retained.
-/

inductive Ground where
  | defaultObject | semantic | listedObject | wages | prohibition
  | restrictedAgent | supplementaryAc
  deriving DecidableEq, Repr

def Ground.choice : Ground → Choice
  | .defaultObject | .prohibition => .defaultAn
  | .semantic | .listedObject | .wages => .ta
  | .restrictedAgent => .inAff
  | .supplementaryAc => .ac

def reason (r : Reading) (w : String) : Ground :=
  if (r.agent = .rice ∧ w = "stamba") ∨ (r.agent = .calf ∧ w = "śakṛt") then
    .restrictedAgent
  else if w ∈ B040.prohibited then .prohibition
  else if r.sense ≠ .ordinary then .semantic
  else if w ∈ B040.extraObjects then .listedObject
  else if r.wages ∧ w = "karman" then .wages
  else if w ∈ B040.acObjects then .supplementaryAc
  else .defaultObject

-- coverage: 3.2.20 | early_eq | Cause, habitual action and compliance supply ṭa outside the indicated exceptions, before 43–44.
-- coverage: 3.2.21 | early_eq | Ordinary listed objects give ṭa and the four supplementary forms give ac on B040's reading.
-- coverage: 3.2.22 | early_eq | Wages license ṭa for lexical karman when the semantic rule is silent.
-- coverage: 3.2.23 | early_eq | The prohibition group retains aṇ despite the otherwise eligible semantic reading.
-- coverage: 3.2.24 | early_eq | The restricted rice and calf pairings select in in the object window.
theorem early_eq (r : Reading) (w : String) :
    early r w = [⟨(reason r w).choice, B040.stem .kr w r.context⟩] := by
  simp only [early, B040.select, Reading.context, B040.simple, B040.make, B040.ordinaryMake,
    reason, Bool.false_eq_true, false_and, if_false, if_true, reduceCtorEq]
  by_cases hp : (r.agent = .rice ∧ w = "stamba") ∨ (r.agent = .calf ∧ w = "śakṛt")
  · simp only [if_pos hp]; rfl
  simp only [if_neg hp]
  by_cases hb : w ∈ B040.prohibited
  · simp only [if_pos hb]; rfl
  simp only [if_neg hb]
  by_cases h : r.sense = .ordinary
  · by_cases he : w ∈ B040.extraObjects
    · simp [h, he, Ground.choice]
    · by_cases hw : r.wages = true ∧ w = "karman"
      · simp [h, he, hw, Ground.choice]; decide
      · by_cases ha : w ∈ B040.acObjects <;> simp [h, he, hw, ha, Ground.choice]
  · simp [h, Ground.choice]

def singleKhac : List String := ["megha", "ṛti", "bhaya"]

private theorem later_selection (w : String) : B041.select w .kr .object .bare =
    if w ∈ B041.twoGrades then [.khac, .an] else
    if w ∈ singleKhac then [.khac] else [] := by
  change (if B041.twoGrades.contains w then [B041.Affix.khac, .an] else
    if singleKhac.contains w then [.khac] else []) = _
  simp

def short (w : String) : Offer := ⟨.khac, some (w ++ "ṅkara")⟩
def long (w : String) : Offer := ⟨.pairedAn, some (w ++ "kāra")⟩

theorem later_eq (w : String) : later w =
    if w ∈ B041.twoGrades then [short w, long w] else
    if w ∈ singleKhac then [short w] else [] := by
  by_cases ht : w ∈ B041.twoGrades
  · simp [B041.twoGrades] at ht
    rcases ht with rfl | rfl | rfl <;> decide
  by_cases hs : w ∈ singleKhac
  · simp [singleKhac] at hs
    rcases hs with rfl | rfl | rfl <;> decide
  simp [later, B041.derive, later_selection, hs, ht]

-- coverage: 3.2.43 | maker_eq | For the three exact objects, khac overrides the general proposal including the semantic ṭa.
-- coverage: 3.2.44 | maker_eq | For kṣema, priya and madra the only two selections are khac and explicit aṇ, with separate stems.
-- connects: Panini.Batch.B040 | Panini.Batch.B041 | maker_eq | The two lexical classes override the earlier kṛ selector and all remaining objects retain its result.
theorem maker_eq (r : Reading) (w : String) :
    offers (.maker r) w =
      if w ∈ B041.twoGrades then [short w, long w] else
      if w ∈ singleKhac then [short w] else
      [⟨(reason r w).choice, B040.stem .kr w r.context⟩] := by
  rw [offers, later_eq, early_eq]
  by_cases ht : w ∈ B041.twoGrades <;> by_cases hs : w ∈ singleKhac <;> simp [ht, hs]

theorem past_eq (t : B043.Time) (w : String) :
    offers (.pastRule t) w =
      if t = .past ∧ prior w ∈ B043.krObjects then
        [⟨.kvip, some (prior w ++ "kṛt")⟩] else [] := by
  by_cases hw : prior w ∈ B043.krObjects <;> cases t <;>
    simp [offers, B043.pastOffer, B043.pastCore, hw, B043.kvipMembers.2.1]

/-! ### Exact conditions on a completed derivation -/

def Licenses (w : String) (c : Choice) : Window → Prop
  | .maker r =>
    if w ∈ B041.twoGrades then c = .khac ∨ c = .pairedAn
    else if w ∈ singleKhac then c = .khac
    else c = (reason r w).choice
  | .pastRule t => t = .past ∧ prior w ∈ B043.krObjects ∧ c = .kvip

theorem offers_iff (window : Window) (w : String) (c : Choice) :
    c ∈ (offers window w).map Offer.choice ↔ Licenses w c window := by
  cases window with
  | maker r =>
    rw [maker_eq, Licenses]
    split
    · simp [short, long]
    · split <;> simp [short]
  | pastRule t =>
    rw [past_eq, Licenses]
    split
    · rename_i h
      simp [h.1, h.2]
    · rename_i h
      simp [← and_assoc, h]

def choices (q : Query) (p : Participant) : List Choice :=
  ((generate q p).map Compound.offer).map Offer.choice

-- coverage: 3.2.89 | choices_iff | In the past-event window kvip needs both the past event and one of the four nominal objects in compound form.
-- connects: Panini.Batch.B023 | Panini.Batch.B043 | choices_iff | Every successful past nominal candidate is retained in a required compound after role, time and lexical checks.
-- connects: Panini.Batch.B023 | Panini.Batch.B041 | choices_iff | Both explicit lexical alternatives survive the compulsory compound step in the maker reading.
theorem choices_iff (q : Query) (p : Participant) (c : Choice) :
    c ∈ choices q p ↔ eligible q p ∧ Licenses (lemmaOf p.nominal) c q.window := by
  unfold choices
  by_cases h : eligible q p
  · rw [recover q p h, offers_iff]
    simp [h]
  · simp [ineligible q p h, h]

theorem two_compounds_iff (q : Query) (p : Participant) :
    (generate q p).length = 2 ↔
      eligible q p ∧ (∃ r, q.window = .maker r) ∧ lemmaOf p.nominal ∈ B041.twoGrades := by
  rw [generate_eq]
  split
  · rename_i h
    rw [List.length_map]
    cases hw : q.window with
    | maker r =>
      rw [maker_eq]; split
      · simp_all
      · split <;> simp_all
    | pastRule t => rw [past_eq]; split <;> simp
  · rename_i h
    simp [h]

theorem two_required_forms (q : Query) (p : Participant)
    (h : (generate q p).length = 2) :
    let w := lemmaOf p.nominal
    generate q p = [required q p (short w), required q p (long w)] ∧
      (short w).stem ≠ (long w).stem := by
  obtain ⟨ok, ⟨r, hw⟩, mem⟩ := (two_compounds_iff q p).mp h
  dsimp only
  constructor
  · rw [generate_eq, if_pos ok, hw, maker_eq, if_pos mem]
    rfl
  · intro he
    have hd := congrArg String.data (Option.some.inj he)
    simp only [String.data_append] at hd
    exact (by decide : "ṅkara".data ≠ "kāra".data) (List.append_cancel_left hd)

theorem at_most_two (q : Query) (p : Participant) : (generate q p).length ≤ 2 := by
  rw [generate_eq]
  split
  · rw [List.length_map]
    cases q.window with
    | maker r =>
      rw [maker_eq]
      split
      · exact Nat.le_refl 2
      · split <;> simp
    | pastRule t => rw [past_eq]; split <;> simp
  · decide

/-- The conflict is observable for every one of the six objects.
At the earlier step every nonordinary sense would offer ṭa. -/
-- connects: Panini.Batch.B040 | Panini.Batch.B041 | semantic_override | Khac displaces the earlier ṭa in all six exact object environments. Explicit aṇ survives in just three.
theorem semantic_override (r : Reading) (w : String) (h : r.sense ≠ .ordinary)
    (hw : w ∈ B041.twoGrades ∨ w ∈ singleKhac) :
    B040.select .kr w r.context = some .ta ∧
      (offers (.maker r) w).map Offer.choice =
        (if w ∈ B041.twoGrades then [.khac, .pairedAn] else [.khac]) := by
  have sep : w ∉ B040.prohibited ∧ w ≠ "stamba" ∧ w ≠ "śakṛt" := by
    simp [B041.twoGrades, singleKhac] at hw
    rcases hw with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> decide
  obtain ⟨hb, hs, ht⟩ := sep
  constructor
  · simp [B040.select, B040.simple, B040.make, B040.ordinaryMake, Reading.context,
      hb, hs, ht, h]
  · rw [maker_eq]
    by_cases hm : w ∈ B041.twoGrades
    · simp [hm, short, long]
    · simp [hm, hw.resolve_left hm, short]

/-! ### Inverse query over the four agentive senses

This replaces the query window with each maker reading. Agent identity
and payment stay fixed. Every match goes through the forward procedure,
so a nonobject or a finite host stays excluded.
-/

def senses : List B040.Reading := [.ordinary, .cause, .habit, .compliance]

def withSense (q : Query) (r : Reading) (s : B040.Reading) : Query :=
  {q with window := .maker {r with sense := s}}

def readingsFor (q : Query) (p : Participant) (r : Reading) (c : Choice) :
    List B040.Reading :=
  senses.filter fun s => (choices (withSense q r s) p).contains c

theorem readings_iff (q : Query) (p : Participant) (r : Reading)
    (c : Choice) (s : B040.Reading) :
    s ∈ readingsFor q p r c ↔ eligible q p ∧
      Licenses (lemmaOf p.nominal) c (.maker {r with sense := s}) := by
  have hs : s ∈ senses := by cases s <;> decide
  rw [readingsFor, List.mem_filter, List.contains_iff_mem, choices_iff, and_iff_right hs]
  rfl

/-- Within this analysis, the choice of suffix can distinguish ordinary
use from cause, habit and compliance, but never separates those three.
This includes all lexical restrictions and the two-choice override. -/
theorem reading_classes (q : Query) (p : Participant) (r : Reading) (c : Choice) :
    readingsFor q p r c ∈ [[], [.ordinary], [.cause, .habit, .compliance], senses] := by
  let test := fun s => (choices (withSense q r s) p).contains c
  have h (s : B040.Reading) (hs : s ≠ .ordinary) : test s = test .cause := by
    unfold test
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, choices_iff, choices_iff]
    simp [withSense, eligible, Licenses, reason, hs]
  change [.ordinary, .cause, .habit, .compliance].filter test ∈ _
  simp only [List.filter_cons, List.filter_nil, h .habit (by decide), h .compliance (by decide)]
  cases test .ordinary <;> cases test .cause <;> simp [senses]

/-! ### Executable contrasts -/

def object (event : Nat) (w : String) (kind : B039.ObjectKind := .created) : Participant :=
  ⟨event, .object w kind, .accusative⟩

def stems (q : Query) (p : Participant) : List (Option String) :=
  (generate q p).map fun x => x.offer.stem

-- connects: Panini.Batch.B040 | Panini.Batch.B043 | work_contrast | The same underlying object karman supports distinct paid, ordinary and past-event spellings through the compound analysis.
theorem work_contrast :
    let work := object 7 "karman"
    stems {event := 7, window := .maker {}} work = [some "karmakāra"] ∧
    stems {event := 7, window := .maker {wages := true}} work = [some "karmakara"] ∧
    stems {event := 7, window := .pastRule .past} work = [some "karmakṛt"] ∧
    stems {event := 7, window := .pastRule .present} work = [] := by decide

theorem all_four_classes :
    let q : Query := {event := 1, window := .maker {}}
    readingsFor q (object 1 "priya") {} .ta = [] ∧
    readingsFor q (object 1 "kumbha") {} .defaultAn = [.ordinary] ∧
    readingsFor q (object 1 "kumbha") {} .ta = [.cause, .habit, .compliance] ∧
    readingsFor q (object 1 "priya") {} .pairedAn = senses ∧
    readingsFor q (object 1 "priya") {} .khac = senses := by decide

/-- The same stem label on a different event, an instrument of the
right event, and a finite host cannot create additional compounds. -/
theorem linked_only :
    let q : Query := {event := 7, window := .maker {sense := .habit}}
    let good := object 7 "kṣema"
    let tool : Participant := ⟨7, .instrument "kṣema", .instrumental⟩
    let candidates := [object 2 "kṣema", good, tool]
    (search q candidates).map Compound.offer =
      [⟨.khac, some "kṣemaṅkara"⟩, ⟨.pairedAn, some "kṣemakāra"⟩] ∧
    search {q with predicateForm := .finite} candidates = [] := by decide

theorem selection_without_spelling :
    let q : Query := {event := 1, window := .maker {}}
    choices q (object 1 "mantra") = [.defaultAn] ∧
    stems q (object 1 "mantra") = [none] ∧
    stems {q with window := .pastRule .past} (object 1 "mantra") = [some "mantrakṛt"] ∧
    stems {q with window := .pastRule .past} (object 1 "su") = [] := by decide

end Panini.Derivation.Upapada
