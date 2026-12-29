import Panini.Derivation.Coreference
import Panini.Derivation.Krtya
import Panini.Grammar.Paradigm
import Panini.Batch.B029
import Panini.Batch.B113
import Panini.Batch.B118
import Panini.Batch.B134
import Panini.Batch.B135
import Panini.Batch.B136
import Panini.Batch.B146

/-!
# Shared reference, modifier order and consequences for the compound

The input gives connected nominals and a proposed reading. In the binary
fragment both source words have the same case and number. The order of the
arguments is specified separately for each reading below. We preserve the
analysis *after* any licensed part-to-whole transfer. We retain both original
case endings on the source words and remove them internally. Only the
compound branch is returned. Failure concerns the chosen route.

The dictionaries, senses and affix projections are those of the imported
batches. Semantic suitability is presupposed, including the intended use of
a gerundive. We do not infer the meaning of a string. Accent statements
concern the indicated local rules. Positions in B136 and B135 are zero
based, those in B134 one based. The few inflected illustrations use
ordinary short-a nominative singular endings at pause, at boundaries with
no additional internal sandhi. No general compound inflector is assumed.

Kāśikāvṛtti on 2.1.60–72 (including the restriction on extending listed
groups), 5.3.92–93, 5.4.70, 6.2.2–3, 26, 38–39, 57 and 6.3.42, 46.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/03/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
-/

namespace Panini.Derivation.SharedModifiers
open Batch Grammar
open B021 (Nominal Analysis Evaluation word)

inductive Reading where
  | opposition
  | honor (e : Evaluation)
  | interrogative (s : B021.Speech)
  | description (e : Evaluation)
  | age
  | nonClass
  | colour (parts : List (Nat × Nat))
  deriving DecidableEq, Repr

/-- For honor give the honoree first. Elsewhere propose the actual order. -/
def order (r : Reading) (x y : Nominal) : Option Analysis :=
  match r with
  | .opposition => B021.ktaOpposition x y
  | .honor e => B021.honor x y e
  | .interrogative sp => B021.interrogative x y sp
  | .description e => B021.kindDescription x y e
  | .age => B021.youth x y
  | .nonClass => B021.nonClassModifier x y
  | .colour parts => B021.colours x y parts

private theorem offered {a : Analysis} {p : Bool} {x y : Nominal}
    (h : B021.offer p x y = some a) : a.first.locus = a.last.locus ∧ a.dvigu = false := by
  obtain ⟨_, hxy, rfl⟩ := (B021.offer_iff ..).mp h
  exact ⟨hxy, rfl⟩

theorem shared {r : Reading} {x y : Nominal} {a : Analysis}
    (h : order r x y = some a) : a.first.locus = a.last.locus ∧ a.dvigu = false := by
  cases r with
  | opposition =>
    obtain ⟨_, he, rfl⟩ := (B021.kta_iff ..).mp h
    exact ⟨he, rfl⟩
  | honor e =>
    change B021.honor x y e = some a at h
    unfold B021.honor at h
    split at h <;> exact offered h
  | interrogative s => cases s <;> exact offered h
  | description | age | nonClass | colour => exact offered h

def interior (a : Analysis) (c : Coreference.Case) (n : Coreference.Number) :=
  Coreference.build ⟨a.first, c, n⟩ ⟨a.last, c, n⟩

def derive (r : Reading) (x y : Coreference.Item) : Option Coreference.Result :=
  if x.form = y.form ∧ x.number = y.number then
    (order r x.term y.term).map (fun a => interior a x.form x.number)
  else none

-- coverage: 1.2.42 | derive_iff | Every successful binary analysis gives a karmadhāraya after any licensed transfer of reference.
-- coverage: 2.4.71 | derive_iff | Shared case and number survive on both source words while the ordered interior has just the two stems.
-- connects: Panini.Batch.B021 | Panini.Derivation.Coreference | derive_iff | Project the actual ordered nominals into the sup and co-reference pipeline.
theorem derive_iff (r : Reading) (x y : Coreference.Item) (z : Coreference.Result) :
    derive r x y = some z ↔
      x.form = y.form ∧ x.number = y.number ∧
      ∃ a, order r x.term y.term = some a ∧ interior a x.form x.number = z ∧
        z.karmadharaya = true ∧ z.members = [a.first.key, a.last.key] ∧
        B018.classify z.source₁.ending = some (.nominal (Coreference.row x.form), x.number) ∧
        B018.classify z.source₂.ending = some (.nominal (Coreference.row y.form), y.number) := by
  unfold derive
  split
  · next h =>
    rw [Option.map_eq_some']
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨hm, hk, h₁, h₂⟩ := Coreference.build_spec
        ⟨a.first, x.form, x.number⟩ ⟨a.last, x.form, x.number⟩
      exact ⟨h.1, h.2, a, ha, rfl, hk.mpr (shared ha).1, hm, h₁, by rw [← h.1, ← h.2]; exact h₂⟩
    · rintro ⟨_, _, a, ha, hz, _⟩
      exact ⟨a, ha, hz⟩
  · next h => simp [← and_assoc, h]

-- coverage: 2.1.60 | opposition_agrees | A matching kta and its negative are processed in exactly the same order as in the dedicated apposition pipeline.
-- connects: Panini.Batch.B021 | Panini.Derivation.Coreference | opposition_agrees | Equality of the two executable compound lists, including failure of case or number agreement.
theorem opposition_agrees (x y : Coreference.Item) :
    (derive .opposition x y).toList = Coreference.apposition x y .opposition := by
  by_cases hc : x.form = y.form <;> by_cases hn : x.number = y.number <;>
    simp [derive, order, Coreference.apposition, hc, hn]
  cases h : B021.ktaOpposition x.term y.term with
  | none => rfl
  | some a =>
    obtain ⟨_, _, rfl⟩ := (B021.kta_iff ..).mp h
    cases x
    cases y
    simp only at hc hn
    subst_vars
    rfl


/-! ## Class questions, choice of affix and two accent positions

A test describes the distinguishing property. The unique match supplies
the locus of the second nominal and of the proposed interrogative. The
unsuffixed choice of 5.3 is kept as a candidate for this test. Its failure
to form a compound leaves the syntactic question available. -/

inductive Query where
  | bare | two | many
  deriving DecidableEq, Repr

def Query.affix : Query → Option B113.Affix
  | .bare => none
  | .two => some .«ḍatarac»
  | .many => some .«ḍatamac»

def Query.key : Query → String
  | .bare => "kim"
  | .two => "katara"
  | .many => "katama"

def target (t : B113.Test) (m : B113.Member) : Nominal :=
  word t.value m.identity (match t.basis with
    | .kind => .genus | .name => .individual | .quality => .quality | .action => .other)

def ask (xs : List B113.Member) (t : B113.Test) (q : Query) : Option Analysis :=
  if t.question ∧ q.affix ∈ B113.options "kim" xs t then
    match xs.filter t.holds with
    | [m] => order (.interrogative .question) (word q.key m.identity) (target t m)
    | _ => none
  else none

private theorem ask_singleton (xs : List B113.Member) (t : B113.Test) (q : Query)
    (m : B113.Member) (h : xs.filter t.holds = [m]) (a : Analysis) :
    ask xs t q = some a ↔
      (xs.map B113.Member.identity).Nodup ∧ t.question = true ∧ t.basis = .kind ∧
      ((q = .two ∧ xs.length = 2) ∨ (q = .many ∧ 2 < xs.length)) ∧
      ⟨word q.key m.identity, target t m, false⟩ = a := by
  have hs := B113.singlesOut_iff xs t
  rw [h] at hs
  have hk : "kim" ∈ B113.pronouns := by decide
  have hp := B113.pronoun_pair "kim" xs t hk
  rw [h] at hp
  have hm := B113.pronoun_many "kim" xs t hk
  have ht : (target t m).sense = .genus ↔ t.basis = .kind := by
    cases hb : t.basis <;> simp [target, word, hb]
  unfold ask
  rw [h]
  have he : (target t m).locus = m.identity := rfl
  change (if t.question ∧ q.affix ∈ B113.options "kim" xs t then
    B021.interrogative (word q.key m.identity) (target t m) .question else none) = some a ↔ _
  cases q <;> simp [B021.inquiry_iff, ht, he, Query.affix, Query.key, hp, hm, hs, word,
    and_assoc, and_left_comm, and_comm]

-- coverage: 2.1.63 | ask_iff | The class question uses the same singled-out referent and test value as the affix selection.
-- coverage: 5.3.92 | ask_iff | The two-member branch requires two distinct identities, with the later class test stricter than selection alone.
-- coverage: 5.3.93 | ask_iff | Among more than two distinct identities only a unique class match in a question yields katama.
-- connects: Panini.Batch.B113 | Panini.Batch.B021 | ask_iff | Exact inverse through optional affix choice and co-predicated interrogative formation.
theorem ask_iff (xs : List B113.Member) (t : B113.Test) (q : Query) (a : Analysis) :
    ask xs t q = some a ↔
      ∃ m, xs.filter t.holds = [m] ∧
      (xs.map B113.Member.identity).Nodup ∧ t.question = true ∧ t.basis = .kind ∧
      ((q = .two ∧ xs.length = 2) ∨ (q = .many ∧ 2 < xs.length)) ∧
      ⟨word q.key m.identity, target t m, false⟩ = a := by
  constructor
  · intro ha
    obtain ⟨m, hm⟩ : ∃ m, xs.filter t.holds = [m] := by
      unfold ask at ha
      split at ha
      · split at ha
        · exact ⟨_, by assumption⟩
        · contradiction
      · contradiction
    exact ⟨m, hm, (ask_singleton xs t q m hm a).mp ha⟩
  · rintro ⟨m, hm, h⟩
    exact (ask_singleton xs t q m hm a).mpr h


def queryAccents (a : Analysis) : B136.Readings :=
  B136.variants (B136.ultimate a.first.key) { head := a.last.key }

-- coverage: 6.2.57 | ask_accents | The two accent readings of a generated class question are distinct for a vocalic head.
-- connects: Panini.Batch.B113 | Panini.Batch.B136 | ask_accents | A successfully derived selection question gives two positions, regardless of the number of alternatives.
theorem ask_accents (xs : List B113.Member) (t : B113.Test) (q : Query)
    (a : Analysis) (h : ask xs t q = some a) (hv : 0 < B136.width t.value) :
    queryAccents a = [[B136.high 2], [B136.high (3 + B136.width t.value - 1)]] ∧
    (queryAccents a).Nodup := by
  obtain ⟨m, _, _, _, _, hq, rfl⟩ := (ask_iff ..).mp h
  rcases hq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
    exact ⟨rfl, B136.distinctVariants _ _ (by change 2 < 3; decide) hv⟩

/-- Apply only the local prohibition to a proposed regular samāsānta.
This is independent of which ending, if any, was licensed upstream. -/
def screened (q n : Nominal) (s : B118.Suffix) :=
  (order (.interrogative .taunt) q n).map fun a =>
    B118.screen ⟨a.first.key, a.last.key, .tatpurusa .karmadharaya, .ordinary, .contempt⟩ s

-- coverage: 2.1.64 | taunt_screen | Co-predicated unsuffixed kim in contempt survives as a compound without the proposed ending.
-- coverage: 5.4.70 | taunt_screen | Every proposed regular samāsānta is suppressed on the taunt branch only after successful composition.
-- connects: Panini.Batch.B021 | Panini.Batch.B118 | taunt_screen | Distinguish a failed compound from a successful one with a prohibited final suffix.
theorem taunt_screen (q n : Nominal) (s : B118.Suffix) :
    screened q n s = if q.key = "kim" ∧ q.locus = n.locus then some [none] else none := by
  by_cases h : q.key = "kim" ∧ q.locus = n.locus
  · rw [if_pos h, screened, order,
      (B021.taunt_iff ..).mpr ⟨h.1, h.2, rfl⟩]
    change some (B118.screen ⟨q.key, n.key, .tatpurusa .karmadharaya, .ordinary, .contempt⟩ s) = _
    rw [h.1]
    rfl
  · simp [screened, order, B021.interrogative, B021.offer, h]

private def students : List B113.Member :=
  [⟨1, "kaṭha", "A", "P", "devadatta"⟩, ⟨2, "kalāpa", "B", "Q", "yajñadatta"⟩,
   ⟨3, "kalāpa", "B", "Q", "somadatta"⟩]

/-- Used with the explicitly given transparent nominative examples only. -/
def citation (x y : String) (g : B029.Gender) : Option (List String) :=
  match B029.compoundGender .ordinary .tatpurusha .other (.plain g) with
  | .masc => Paradigm.derive? (x ++ y) .masc .nom 1
  | .neut => Paradigm.derive? (x ++ y) .neuter .nom 1
  | .fem => none

def queryForm (xs : List B113.Member) (t : B113.Test) (q : Query) :=
  (ask xs t q).bind fun a => citation a.first.key a.last.key .masc

-- connects: Panini.Batch.B113 | Panini.Grammar.Paradigm | query_controls | The same class value with two and three alternatives gives different compounds at pause, but names, repeats and bare kim fail.
theorem query_controls :
    let k : B113.Test := ⟨.kind, "kaṭha", true⟩
    let d : B113.Test := ⟨.name, "devadatta", true⟩
    let xs := students.take 2
    queryForm xs k .two = some ["katarakaṭhaḥ"] ∧
    queryForm students k .many = some ["katamakaṭhaḥ"] ∧
    queryForm students k .two = none ∧ queryForm xs k .bare = none ∧
    queryForm students ⟨.kind, "kalāpa", true⟩ .many = none ∧
    B113.options "kim" xs d = [none, some .«ḍatarac»] ∧ queryForm xs d .two = none ∧
    screened (word "kim" 1) (word "rājan" 1) .ac = some [none] ∧
    screened (word "katara" 1) (word "rājan" 1) .ac = none := by decide


/-! ## Praise, order and the boundary of a fixed group

Supply the original segmentation. A single lexical key represents
a simple word only. A recognized fixed group can stand on its own,
including the three Vedic examples with locative forms. It cannot be
reinterpreted as a simple word by flattening its spelling. -/

inductive Head where
  | simple (x : Nominal)
  | fixed (parts : List String)
  deriving DecidableEq, Repr

def head? (v : Bool) (parts : List String) (i : Nat) : Option Head :=
  match parts with
  | [x] => some (.simple (word x i))
  | _ => if B022.fixedGroup v parts then some (.fixed parts) else none

def honor? (v : Bool) (parts : List String) (i : Nat) (m : Nominal) (e : Evaluation) :=
  match head? v parts i with
  | some (.simple x) => order (.honor e) x m
  | _ => none

-- coverage: 2.1.72 | fixed_closed | Every recognized whole in the seven-entry sample stands independently and excludes further attachment of a praise term.
-- connects: Panini.Batch.B022 | Panini.Batch.B021 | fixed_closed | Keeping the segmentation prevents feeding a fixed group into an otherwise available honor construction.
theorem fixed_closed (v : Bool) (parts : List String) (i : Nat) (m : Nominal)
    (h : B022.fixedGroup v parts = true) :
    head? v parts i = some (.fixed parts) ∧ honor? v parts i m .praise = none := by
  have hh : head? v parts i = some (.fixed parts) := by
    unfold head?
    split
    · subst_vars
      contradiction
    · simp [h]
  simp [hh, honor?]

/-- Adapt literal mahat only where it was subsequently placed first.
Keep local accent licenses separate from the changed stem. The accent
operation is keyed to the original lexical form. -/
def honorMembers (a : Analysis) : String × String :=
  (if a.first.key = "mahat" then B146.mahat a.first.locus (.member a.last.locus)
    else a.first.key, a.last.key)

def mahatReadings (a : Analysis) :=
  B136.lexical (B136.ultimate a.first.key) a.last.key .praise

-- coverage: 2.1.61 | mahat_iff | Co-referential laudatory mahat comes first, with an exact condition on subsequent accent retention.
-- coverage: 6.3.46 | mahat_iff | The honor analysis necessarily triggers mahā even if there is no listed accent license.
-- coverage: 6.2.38 | mahat_iff | Ten heads of the laudatory mahat construction preserve the second-vowel acute.
-- coverage: 6.2.39 | mahat_iff | Vaiśvadeva gives the same retained position for mahat.
-- connects: Panini.Batch.B021 | Panini.Batch.B146 | mahat_iff | The order and referent test for an honor agree with the condition determining the first stem.
-- connects: Panini.Batch.B146 | Panini.Batch.B136 | mahat_iff | The contracted and lexical readings remain linked to the same analysis and head.
theorem mahat_iff (v : Bool) (x : String) (i j : Nat) (e : Evaluation) (a : Analysis) :
    honor? v [x] i (word "mahat" j) e = some a ↔
      e = .praise ∧ j = i ∧ a = ⟨word "mahat" j, word x i, false⟩ ∧
      honorMembers a = ("mahā", x) ∧
      mahatReadings a = (if x ∈ B136.mahatHeads ∨ x = "vaiśvadeva" then [[B136.high 1]] else []) := by
  change B021.honor (word x i) (word "mahat" j) e = some a ↔ _
  rw [B021.initial_honor_iff _ _ _ _ (by change "mahat" ∈ B021.initialHonor; decide)]
  constructor
  · rintro ⟨he, hj, rfl⟩
    change j = i at hj
    refine ⟨he, hj, rfl, ?_, ?_⟩
    · simp [honorMembers, word, B146.mahat, hj]
    · change B136.keep (B136.ultimate "mahat")
        (B136.mahatHeads.contains x || x == "vaiśvadeva") = _
      simp only [B136.keep, Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq]
      rfl
  · rintro ⟨he, hj, rfl, _⟩
    exact ⟨he, hj, rfl⟩

-- coverage: 2.1.62 | postposed | For any of the three final honor terms the actual interior places the honoree first.
-- connects: Panini.Batch.B021 | Panini.Derivation.Coreference | postposed | Reverse the position of praise and remove both source endings while retaining co-reference.
theorem postposed (v : Bool) (x : String) (i : Nat) (m : Nominal) (e : Evaluation)
    (hm : m.key ∈ B021.finalHonor) (c : Coreference.Case) (n : Coreference.Number) :
    (honor? v [x] i m e).map (fun a => (interior a c n).members) =
      if e = .praise ∧ i = m.locus then some [x, m.key] else none := by
  change (B021.honor (word x i) m e).map _ = _
  by_cases h : e = .praise ∧ i = m.locus
  · rw [if_pos h, (B021.final_honor_iff _ _ _ _ hm).mpr ⟨h.1, h.2, rfl⟩]
    rfl
  · simp [B021.honor, B021.honor_lists_disjoint _ hm, B021.offer, hm, word, h]

def honorForm (v : Bool) (parts : List String) (m : String) :=
  (honor? v parts 0 (word m 0) .praise).bind fun a =>
    citation (honorMembers a).1 (honorMembers a).2 .masc

theorem honor_controls :
    honorForm false ["puruṣa"] "mahat" = some ["mahāpuruṣaḥ"] ∧
    honorForm false ["aśva"] "nāga" = some ["aśvanāgaḥ"] ∧
    honorForm false ["puruṣa"] "parama" = some ["paramapuruṣaḥ"] ∧
    (B021.honor (word "mayūravyaṃsaka" 0) (word "parama" 0) .praise).isSome = true ∧
    head? false ["mayūra", "vyaṃsaka"] 0 = some (.fixed ["mayūra", "vyaṃsaka"]) ∧
    honorForm false ["mayūra", "vyaṃsaka"] "parama" = none ∧
    head? false ["haste", "gṛhya"] 0 = none ∧
    head? true ["haste", "gṛhya"] 0 = some (.fixed ["haste", "gṛhya"]) := by decide


/-! ## The same nominal as jāti and ajāti

The three ya affixes are selected by the earlier derivation, including
its optional analyses. The lexical pitch is an input for each surviving
stem. Here we compare local retention, before inter-member sandhi. -/

def gerundive (i : Nat) (f : B037.Form) : Nominal :=
  { key := f.2, locus := i, origin := match f.1 with
    | .yat => .yat | .nyat => .nyat | .kyap => .kyap }

def attached (b : B036.Base) (r : B037.RRoot) (left : String) (i : Nat) (x : Nominal) :=
  (Krtya.derive b r left).filterMap (fun f => order .nonClass (gerundive i f) x)

private theorem attach_one (i : Nat) (x : Nominal) (f : B037.Form) :
    order .nonClass (gerundive i f) x =
      if x.sense ≠ .genus ∧ i = x.locus then some ⟨gerundive i f, x, false⟩ else none := by
  have hk : (gerundive i f).origin ∈ B021.krtya := by
    cases f with
    | mk a s => cases a <;> simp [gerundive, B021.krtya]
  have hi : (gerundive i f).locus = i := rfl
  simp [order, B021.nonClassModifier, B021.offer, hk, hi]

-- coverage: 2.1.68 | attached_eq | Exactly the ordered alternatives generated for the matched root survive when the same-locus head is not a class.
-- connects: Panini.Derivation.Krtya | Panini.Batch.B021 | attached_eq | A proved projection of all and only the generated ya forms into ordered non-class analyses.
theorem attached_eq (b : B036.Base) (r : B037.RRoot) (left : String) (i : Nat) (x : Nominal) :
    attached b r left i x =
      if b = Krtya.base r ∧ x.sense ≠ .genus ∧ i = x.locus
      then (r.stems left).map (fun f => (⟨gerundive i f, x, false⟩ : Analysis))
      else [] := by
  rw [attached, Krtya.derive_eq]
  by_cases hb : b = Krtya.base r
  · by_cases h : x.sense ≠ .genus ∧ i = x.locus <;>
      simp [hb, attach_one, h]
  · simp [hb]

-- coverage: 6.2.2 | attached_accent | Every generated kṛtya member preserves its supplied lexical pitch in this tatpuruṣa reading.
-- connects: Panini.Derivation.Krtya | Panini.Batch.B134 | attached_accent | The retained pitch is conditioned on the actual derivational origin of the first member.
theorem attached_accent {b : B036.Base} {r : B037.RRoot} {left : String} {i : Nat}
    {x : Nominal} {a : Analysis} (h : a ∈ attached b r left i x) (pitch : B134.Accent) :
    B134.assign { first := if a.first.origin ∈ B021.krtya then .krtya else .other }
      a.first.key a.last.key (some pitch) = pitch := by
  rw [attached_eq] at h
  split at h
  · obtain ⟨⟨s, k⟩, _, rfl⟩ := List.mem_map.mp h
    cases s <;> rfl
  · contradiction

-- coverage: 2.1.65 | class_partition | A neutral poṭādi analysis blocks all generated gerundive attachments to that same class nominal.
-- coverage: 2.1.66 | class_partition | Conventional praise shares the class requirement, and no gerundive alternative evades it.
-- connects: Panini.Batch.B021 | Panini.Derivation.Krtya | class_partition | The jāti test excludes the entire opposite list, including optional suffix choices.
theorem class_partition (x m : Nominal) (e : Evaluation)
    (b : B036.Base) (r : B037.RRoot) (left : String) (i : Nat) :
    (order (.description e) x m).isSome = true ↔
      x.sense = .genus ∧ x.locus = m.locus ∧
      ((e = .neutral ∧ m.key ∈ B021.potadi) ∨
       (e = .praise ∧ m.key ∈ B021.conventionalPraise)) ∧
      attached b r left i x = [] := by
  by_cases h : x.sense = .genus <;> cases e <;>
    simp [order, B021.kindDescription, B021.offer_exists, h, attached_eq, and_comm]

/-- The head's lexical gender controls the ordinary tatpuruṣa ending.
Aśva and go do not have to agree with neuter prakāṇḍa in gender. -/
def descriptionForm (x m : Nominal) (e : Evaluation) :=
  (order (.description e) x m).bind fun a =>
    match a.last.key with
    | "prakāṇḍa" => citation a.first.key a.last.key .neut
    | "dhūrta" | "śrotriya" => citation a.first.key a.last.key .masc
    | _ => none

-- connects: Panini.Batch.B029 | Panini.Grammar.Paradigm | description_controls | Final-member gender yields distinct pause endings with the class and evaluation tests still active.
theorem description_controls :
    let k := word "kaṭha" 1 .genus
    let d := word "dhūrta" 1
    let p := word "prakāṇḍa" 1
    descriptionForm k d .neutral = some ["kaṭhadhūrtaḥ"] ∧
    descriptionForm k d .reproach = none ∧
    descriptionForm (word "aśva" 1 .genus) p .praise = some ["aśvaprakāṇḍam"] ∧
    descriptionForm (word "go" 1 .genus) p .praise = some ["goprakāṇḍam"] ∧
    descriptionForm (word "devadatta" 1 .individual) d .neutral = none ∧
    (attached (Krtya.base .kr) .kr "" 1 (word "śīta" 1 .quality)).map
      (fun a => a.first.key) = ["kṛtya", "kārya"] ∧
    attached (Krtya.base .kr) .kr "" 1 k = [] := by
  simp only [attached_eq]
  decide


/-! ## Colour transfer and age

For a colour borne by a part the directed edge changes the locus of
predication, leaving the actual lexical accent available. The accent
comparison uses the shared sāraṅga sample, not the other pattern names.
For age we use the attested shared first-member spelling as lexical data,
without attempting to generalize feminine morpheme removal from yuvati.
-/

-- coverage: 2.1.69 | colour_transfer | An admissible part can predicate a hue of the whole, giving the same ordered members and common denotation as direct predication.
-- coverage: 6.2.3 | colour_transfer | The two hue words before sāraṅga retain their respective original accent across the change of locus.
-- connects: Panini.Batch.B021 | Panini.Batch.B134 | colour_transfer | The accent pass takes the transferred colour analysis and preserves the supplied pitch.
-- connects: Panini.Batch.B021 | Panini.Derivation.Coreference | colour_transfer | A directed part relation suffices to make both source predicates apply to the same whole.
theorem colour_transfer (s : String) (i j : Nat) (parts : List (Nat × Nat))
    (tone : B134.Accent) (c : Coreference.Case) (n : Coreference.Number)
    (hs : s = "kṛṣṇa" ∨ s = "lohita") :
    let x := word s i .quality
    let y := word "sāraṅga" j .quality
    let a : Analysis := ⟨word s j .quality, y, false⟩
    order (.colour parts) x y = (if i = j ∨ (i,j) ∈ parts then some a else none) ∧
    (interior a c n).karmadharaya = true ∧ (interior a c n).members = [s, "sāraṅga"] ∧
    B134.assign {} a.first.key a.last.key (some tone) = tone := by
  intro x y a
  refine ⟨?_, ?_, rfl, ?_⟩
  · rcases hs with rfl | rfl <;> by_cases hp : (i, j) ∈ parts <;> by_cases hi : i = j <;>
      simp [x, y, a, order, B021.colours, B021.offer, word, hp, hi]
  · exact (Coreference.build_spec ..).2.1.mpr rfl
  · rcases hs with rfl | rfl <;> rfl

example :
    let x := word "kṛṣṇa" 7 .quality
    let y := word "sāraṅga" 9 .quality
    (order (.colour [(7,9)]) x y).bind (fun a => citation a.first.key a.last.key .masc) =
      some ["kṛṣṇasāraṅgaḥ"] ∧
    order (.colour [(9,7)]) x y = none ∧
    order (.colour [(7,8), (8,9)]) x y = none := by decide

/-- Here yuva is a supplied compound form common to the two analyses. -/
def ageMembers (x y : Nominal) :=
  (order .age x y).map fun a => ("yuva", a.last.key)

-- coverage: 2.1.67 | age_inverse | The normalized yuva member has two possible origins, distinguished by each of the four paired head forms.
theorem age_inverse (x y : Nominal) :
    ageMembers x y = some ("yuva", y.key) ↔
      ((x.key = "yuvan" ∧ y.key ∈ B021.masculineAge) ∨
       (x.key = "yuvati" ∧ y.key ∈ B021.feminineAge)) ∧ x.locus = y.locus := by
  simp [ageMembers, order, B021.youth_iff, and_assoc]

theorem age_distinct (s : String) (i : Nat) :
    ageMembers (word "yuvan" i) (word s i) = some ("yuva", s) →
    ageMembers (word "yuvati" i) (word s i) = none := by
  intro h
  have h' := (age_inverse (word "yuvan" i) (word s i)).mp h
  simp [word, B021.masculineAge] at h'
  rcases h' with rfl | rfl | rfl | rfl <;>
    simp [ageMembers, order, B021.youth, B021.offer, word, B021.feminineAge]

example : ageMembers (word "yuvati" 1) (word "palitā" 1) = some ("yuva", "palitā") ∧
    (ageMembers (word "yuvan" 1) (word "palita" 1)).bind
      (fun p => citation p.1 p.2 .masc) = some ["yuvapalitaḥ"] := by decide


/-! ## Kumārī, normalization and the two contexts of garbhiṇī

The women-only list contains garbhiṇī, also the head of a distinct
construction for a quadruped species. We use feminine kumārī in the
first case and a supplied species analysis in the second. Headwords in
the shared part of śramaṇādi remain dictionary keys as in B022. -/

def kumari : B146.Feminine := { trunk := "kumār", ending := .longI }

def young (g : B022.Gender) (s : String) (i j : Nat) (d : B135.Reading) :=
  (B022.youth g s i j).map fun p =>
    let first := if g = .feminine then B146.puStem kumari .karmadharaya else p.1
    ((first, p.2), B135.kumara (B136.width p.2 - 1) .karmadharaya first p.2 .sramanadi d)

-- coverage: 2.1.70 | young_eq | Both gender restrictions of the sampled śramaṇādi list survive normalization of kumārī.
-- coverage: 6.3.42 | young_eq | For licensed feminine kumārī the first member is the corresponding masculine stem.
-- coverage: 6.2.26 | young_eq | Every accepted head preserves the third-vowel acute on either reading of kumāra retention.
-- connects: Panini.Batch.B022 | Panini.Batch.B146 | young_eq | The earlier list and gender check feeds the actual feminine stem into puṃvadbhāva.
-- connects: Panini.Batch.B146 | Panini.Batch.B135 | young_eq | The resulting kumāra is the member on which the accent rule operates.
theorem young_eq (g : B022.Gender) (s : String) (i j : Nat) (d : B135.Reading) :
    young g s i j d =
      if i = j ∧ ((g = .feminine ∧ s ∈ B022.women) ∨
        ((g = .masculine ∨ g = .feminine) ∧ s ∈ B022.shared))
      then [(("kumāra", s), [⟨2, .udatta⟩])] else [] := by
  unfold young B022.youth
  by_cases h : i = j ∧ ((g = .feminine ∧ s ∈ B022.women) ∨
      ((g = .masculine ∨ g = .feminine) ∧ s ∈ B022.shared))
  · simp only [if_pos h]
    have hs : s ≠ "pratyenas" := by
      intro e
      subst s
      rcases h.2 with ⟨_, h⟩ | ⟨_, h⟩
      · exact (by decide : "pratyenas" ∉ B022.women) h
      · exact (by decide : "pratyenas" ∉ B022.shared) h
    have hu : B146.puStem kumari .karmadharaya = "kumāra" := rfl
    simp [hu, B135.kumara, hs, B135.preserve, B135.kumaraFrame]
  · simp [h]

/-- Only the first argument varies. The proposed second term is
garbhiṇī at j. For a kumārī the caller supplies the age reading. For
any other key the input gives the species or non-species interpretation.
We reserve the key kumārī for the former use. -/
def pregnancy (x : Nominal) (legs j : Nat) : List B022.Members :=
  if x.key = kumari.original then
    (young .feminine "garbhiṇī" x.locus j .narrow).map Prod.fst
  else B022.pregnant x.key legs (x.sense == .genus) x.locus j

-- coverage: 2.1.70 | pregnancy_iff | Garbhiṇī with a co-referential kumārī gets the normalized first member via the women-only list.
-- coverage: 2.1.71 | pregnancy_iff | Outside the reserved kumārī use only co-referential four-legged species survive, excluding individual names.
-- connects: Panini.Batch.B021 | Panini.Batch.B022 | pregnancy_iff | The same nominal's sense and locus determine the quadruped restriction with the same second word as in the age construction.
theorem pregnancy_iff (x : Nominal) (legs j : Nat) (p : B022.Members) :
    p ∈ pregnancy x legs j ↔
      x.locus = j ∧
      ((x.key = "kumārī" ∧ p = ("kumāra", "garbhiṇī")) ∨
       (x.key ≠ "kumārī" ∧ x.sense = .genus ∧ legs = 4 ∧ p = (x.key, "garbhiṇī"))) := by
  have hk : kumari.original = "kumārī" := rfl
  by_cases h : x.key = "kumārī"
  · have hg : "garbhiṇī" ∈ B022.women := by decide
    by_cases hj : x.locus = j <;> simp [pregnancy, hk, h, young_eq, hg, hj]
  · by_cases hj : x.locus = j <;> by_cases hl : legs = 4 <;>
      by_cases hs : x.sense = .genus <;>
      simp [pregnancy, hk, h, B022.pregnant, hj, hl, hs]

theorem pregnancy_controls :
    pregnancy (word "kumārī" 7) 2 7 = [("kumāra", "garbhiṇī")] ∧
    young .masculine "garbhiṇī" 7 7 .broad = [] ∧
    pregnancy (word "go" 7 .genus) 4 7 = [("go", "garbhiṇī")] ∧
    pregnancy (word "kālākṣī" 7 .individual) 4 7 = [] ∧
    pregnancy (word "brāhmaṇī" 7 .genus) 2 7 = [] ∧
    pregnancy (word "go" 7 .genus) 4 8 = [] := by decide

end Panini.Derivation.SharedModifiers
