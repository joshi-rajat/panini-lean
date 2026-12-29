import Panini.Batch.B037
import Panini.Batch.B064
import Panini.Batch.B067
import Panini.Batch.B072
import Panini.Batch.B073
import Panini.Batch.B158
import Panini.Batch.B170
import Panini.Batch.B200
import Panini.Elision
import Panini.Grammar.Paradigm

/-!
# Two successive taddhitas in the calendar

An instrumental nakṣatra supplies the name of a particular night. Its
designation as a *full moon* is a further input. A nominative full-moon
name can in turn name a half-month, month or year. The first use as a
name in 4.2.5 and the conventional calendar name in 4.2.21 are separate
conditions. There is no astronomical inference. We assume a connected
paraphrase and the choice to form a derivative at each stage.

Only the five single mansions in B072 and the corresponding calendar
names below are included. We add māghī to B073's finite sample by the
regular prescription. The citation keys śravaṇā and aśvattha follow the
explicit readings at 4.2.5, 22 and 23. We use B072's named specific
interval branch for the occurrence of lup and stipulate these two keys.
We do not infer their genders by a general rule for lup. For discussion
of the exceptional mention of aśvattha see Bālamanoramā under 22.
Descriptive śrāvaṇī and āśvatthī are kept distinct from these keys.

Kāśikā, Nyāsa and the corresponding teaching examples
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.116.htm
* https://avg-sanskrit.org/sutras/4-1-15.html
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.2.3.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.2.5.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.2.21.htm
* https://ashtadhyayi.com/sutraani/msk1766 (the explicit māghī example)
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.2.22.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.2.23.htm
* https://ashtadhyayi.com/sutraani/plsk401 (the optional t in kārttika)
-/
namespace Panini.Derivation.NamedRelation

open Batch
open B072 (Star Use)

def base : Star → String
  | .pusya => "puzya"
  | .magha => "maGA"
  | .krttika => "kfttikA"
  | .sravana => "SravaRa"
  | .asvattha => "aSvatTa"

/-- Just the SLP1 alphabet needed by the five bases and their derivatives. -/
def iast (xs : List Char) : String :=
  String.join (xs.map fun c => match c with
    | 'A' => "ā" | 'I' => "ī" | 'O' => "au" | 'f' => "ṛ"
    | 'G' => "gh" | 'S' => "ś" | 'z' => "ṣ" | 'R' => "ṇ"
    | 'T' => "th" | x => String.singleton x)

def rootOfPusya (d : B037.Denotation) (r : B037.Role) : Option Star := do
  let (affix, w) ← B037.namedKyap .pus d r
  guard (affix = .kyap ∧ w = iast (base .pusya).toList)
  return .pusya

-- coverage: 3.1.116 | pusya_origin | The kyap formation from puṣ supplies the puṣya mansion only on its locus reading.
theorem pusya_origin (d : B037.Denotation) (r : B037.Role) :
    rootOfPusya d r = some .pusya ↔ d = .nakshatra ∧ r = .locus := by
  cases d <;> cases r <;> decide

def first (s : Star) (u : Use) (c : B072.CaseForm) : List B072.Result :=
  B072.derive c (.star s) (.linked (.time .night) u) .feminine

def lost (s : Star) (u : Use) : Bool :=
  decide (u = .name ∧ (s = .sravana ∨ s = .asvattha))

-- coverage: 4.2.3 | first_eq | The five instrumental mansions supply an underlying aṇ for an explicitly specified night.
-- coverage: 4.2.5 | first_eq | The two lexical exceptions lose that affix under the first naming condition.
theorem first_eq (s : Star) (u : Use) (c : B072.CaseForm) :
    first s u c = if c = .instrumental then
      [if lost s u then .lup .«aṇ» else .keep .«aṇ»] else [] := by
  cases s <;> cases u <;> cases c <;> decide

def aTerm : Elision.Term B072.Affix := ⟨.«aṇ», ⟨.a, []⟩⟩

def slot : B072.Result → Elision.Slot B072.Affix
  | .keep .«aṇ» => .overt aTerm
  | .lup .«aṇ» => .elided (.named .lup) aTerm
  | _ => .vacant

/-- The vārttika cited under 4.2.3 removes the y of puṣya. B158's
lexical y table only samples tiṣya in this context, so the puṣya
extension is explicit here. Its final a is handled by the ordinary
taddhita rule. Marker-stripped a is then attached. -/
def overtChanges (w : List Char) : List Char :=
  let beforeA := if w = "puzya".toList then "puza".toList else w
  let strong := B170.strengthen (.taddhita .nit false) beforeA
  B158.aiEdit (.tad .lunarTime) strong ++ ['a']

def timeStem (s : Star) (i : B072.Result) : List Char :=
  let editing : Elision.Effect B072.Affix (List Char) :=
    ⟨.anga, (· == .«aṇ»), overtChanges⟩
  editing.run (slot i) (base s).toList

-- coverage: 1.1.63 | visible_grade | Both paths preserve the aṇ label and only overt aṇ triggers the base operations.
-- coverage: 7.2.117 | visible_grade | Initial vṛddhi changes the first-stage stem on all and only the overt aṇ paths of these five bases.
-- connects: Panini.Batch.B072 | Panini.Elision | visible_grade | The actual nakṣatra decision supplies the retained label and the lup flag.
-- connects: Panini.Elision | Panini.Batch.B170 | visible_grade | The licence for the initial grade operation is removed by lup.
theorem visible_grade {s : Star} {u : Use} {c : B072.CaseForm} {i : B072.Result}
    (h : i ∈ first s u c) :
    (slot i).condition .other = some .«aṇ» ∧
    ((slot i).lumat = some .lup ↔ lost s u = true) ∧
    (timeStem s i = (base s).toList ↔ lost s u = true) := by
  rw [first_eq] at h
  split at h
  · obtain rfl := List.mem_singleton.mp h
    cases s <;> cases u <;> decide
  · contradiction

structure Night where
  origin : B072.Result
  citation : String
  deriving Repr, DecidableEq

def night (s : Star) (i : B072.Result) : Night :=
  let t := timeStem s i
  let w := iast t
  let key := match (slot i).condition .anga with
    | some .«aṇ» =>
      let route := B064.aChoice false .general .ordinary {stem := w, suffixName := "aṇ"}
      if route = .ngip then iast (B158.aiEdit .feminineI t ++ ['I']) else w
    | _ => if s = .sravana then w.dropRight 1 ++ "ā" else w
  ⟨i, key⟩

def nights (s : Star) (u : Use) (c : B072.CaseForm) : List Night :=
  (first s u c).map (night s)

def citation (s : Star) (u : Use) : String :=
  match s with
  | .pusya => "pauṣī"
  | .magha => "māghī"
  | .krttika => "kārttikī"
  | .sravana => if u = .name then "śravaṇā" else "śrāvaṇī"
  | .asvattha => if u = .name then "aśvattha" else "āśvatthī"

-- coverage: 4.1.15 | nights_eq | The surviving aṇ selects ṅīp for the feminine night. The two lup paths use their stipulated citation forms.
-- coverage: 6.4.148 | nights_eq | Overt aṇ formation and attachment of feminine ī each lose the corresponding final vowel.
-- connects: Panini.Batch.B072 | Panini.Batch.B064 | nights_eq | Only the surviving instrumental aṇ enters the feminine suffix selector.
-- connects: Panini.Batch.B158 | Panini.Batch.B170 | nights_eq | The five lexical stems are checked after first-vowel grade and the two final-vowel edits.
theorem nights_eq (s : Star) (u : Use) (c : B072.CaseForm) :
    nights s u c = if c = .instrumental then
      [⟨if lost s u then .lup .«aṇ» else .keep .«aṇ», citation s u⟩] else [] := by
  cases s <;> cases u <;> cases c <;> decide

/-! ## Calendar names

The occurrence of that full moon *in* a particular interval is a premise.
The `moonCase` records the case of the full-moon noun in this paraphrase.
The calendar name is an uninflected masculine stem at this stage. -/

structure Frame where
  starCase : B072.CaseForm := .instrumental
  fullMoon : Bool := true
  moonCase : B073.Case := .nom
  interval : B073.Interval := .month
  conventional : Bool := true
  deriving DecidableEq, Repr

def Frame.valid (f : Frame) : Prop :=
  f.starCase = .instrumental ∧ f.fullMoon ∧ f.moonCase = .nom ∧
    B073.calendar f.interval ∧ f.conventional

instance (f : Frame) : Decidable f.valid := by unfold Frame.valid; infer_instance

def defaultMoon (w : String) : List B073.Affix :=
  (B067.propose 42021 (.simple w)).toList.filterMap fun intro =>
    if intro.suffix = .aN then some .«aṇ» else none

def proposals (f : Frame) (w : String) : List B073.Affix :=
  let r := B073.Reading.fullMoonIn f.interval f.conventional
  if f.fullMoon then
    if w = "māghī" then
      B073.permit (f.moonCase = B073.supportingCase r ∧ B073.fits r = true)
        (defaultMoon w)
    else B073.select w f.moonCase r
  else []

def options (s : Star) (u : Use) : List B073.Affix :=
  match s with
  | .pusya | .magha => [.«aṇ»]
  | .krttika => [.«aṇ», .«ṭhak»]
  | .sravana => if u = .name then [.«aṇ», .«ṭhak»] else []
  | .asvattha => if u = .name then [.«ṭhak»] else []

-- coverage: 4.1.83 | proposals_eq | The ordinary aṇ proposed in the earlier heading supplies māghī in the named calendar context.
-- coverage: 4.2.21 | proposals_eq | A nominative full moon must name a conventional calendar interval, including pauṣī and māghī.
-- coverage: 4.2.22 | proposals_eq | The aśvattha citation requires ṭhak alone in the sampled frame.
-- coverage: 4.2.23 | proposals_eq | Śravaṇā and kārttikī retain aṇ beside ṭhak.
-- connects: Panini.Batch.B067 | Panini.Batch.B073 | proposals_eq | Apply the shared full-moon restrictions to the ordinary aṇ of māghī and to the closed B073 alternatives.
theorem proposals_eq (s : Star) (u : Use) (f : Frame) :
    proposals f (citation s u) =
      if f.fullMoon ∧ f.moonCase = .nom ∧ B073.calendar f.interval ∧ f.conventional
      then options s u else [] := by
  have h (w : String) : proposals f w =
      if f.fullMoon ∧ f.moonCase = .nom ∧ B073.calendar f.interval ∧ f.conventional
      then (if w = "māghī" then defaultMoon w else
        B073.choices w (.fullMoonIn f.interval f.conventional)) else [] := by
    by_cases m : w = "māghī" <;> cases hf : f.fullMoon <;>
      simp [proposals, B073.select, B073.permit, B073.supportingCase, B073.fits, hf, m]
  rw [h]
  split
  · cases s <;> cases u <;> rfl
  · rfl

/-- A single late optional site, after both suffix selections. B073
keeps both t's in its input key. No form with one t is resubmitted
to that lexical test. -/
def spellings (w : String) : List String :=
  match w.toList with
  | 'k' :: 'ā' :: 'r' :: 't' :: 't' :: rest =>
    (B200.clusterChoices .r .t .t).map fun cs =>
      if cs = [.r, .t] then String.mk (['k','ā','r','t'] ++ rest) else w
  | _ => [w]

structure Path where
  moon : Night
  outer : B073.Affix
  stem : String
  deriving DecidableEq, Repr

def derive (s : Star) (u : Use) (f : Frame) : List Path :=
  (nights s u f.starCase).flatMap fun n =>
    (proposals f n.citation).flatMap fun a =>
      (spellings (B073.stem n.citation a)).map fun w => ⟨n, a, w⟩

/-- A reference inventory in which the affix and spelling alternatives
are stated independently of the selection and sound operations. -/
def inventory : Star → List (B073.Affix × String)
  | .pusya => [(.«aṇ», "pauṣa")]
  | .magha => [(.«aṇ», "māgha")]
  | .krttika => [(.«aṇ», "kārttika"), (.«aṇ», "kārtika"),
                 (.«ṭhak», "kārttikika"), (.«ṭhak», "kārtikika")]
  | .sravana => [(.«aṇ», "śrāvaṇa"), (.«ṭhak», "śrāvaṇika")]
  | .asvattha => [(.«ṭhak», "āśvatthika")]

def accepts (s : Star) (u : Use) : Bool :=
  decide (s ∉ [Star.sravana, .asvattha] ∨ u = .name)

def record (s : Star) (u : Use) : Night :=
  ⟨if lost s u then .lup .«aṇ» else .keep .«aṇ», citation s u⟩

-- coverage: 8.4.65 | derive_eq | Only the rtt window permits loss of one t, independently in each of the two kṛttikā derivatives.
-- connects: Panini.Batch.B072 | Panini.Batch.B073 | derive_eq | The first night citation is the supporting word for the second selection. Lup at stage one coexists with a fresh overt suffix at stage two.
-- connects: Panini.Batch.B073 | Panini.Batch.B200 | derive_eq | The nominal suffix branches precede the single optional consonant loss, giving four distinct stems in the kṛttikā case.
theorem derive_eq (s : Star) (u : Use) (f : Frame) :
    derive s u f = if f.valid ∧ accepts s u then
      (inventory s).map (fun p => ⟨record s u, p.1, p.2⟩) else [] := by
  rw [derive, nights_eq]
  by_cases hc : f.starCase = .instrumental
  · rw [if_pos hc]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, proposals_eq,
      Frame.valid, hc, true_and]
    by_cases h : f.fullMoon ∧ f.moonCase = .nom ∧ B073.calendar f.interval ∧ f.conventional
    · simp only [h, if_true, true_and]
      cases s <;> cases u <;> rfl
    · simp [h]
  · simp [hc, Frame.valid]

theorem derive_iff (s : Star) (u : Use) (f : Frame) (p : Path) :
    p ∈ derive s u f ↔
      f.valid ∧ accepts s u ∧ p.moon = record s u ∧ (p.outer, p.stem) ∈ inventory s := by
  rw [derive_eq]
  split
  · next h =>
    rw [List.mem_map]
    constructor
    · rintro ⟨⟨a, w⟩, hm, rfl⟩
      exact ⟨h.1, h.2, rfl, hm⟩
    · rintro ⟨_, _, hm, he⟩
      exact ⟨(p.outer, p.stem), he, by rw [← hm]⟩
  · next h =>
    exact iff_of_false (by simp) (fun ⟨v, ok, _⟩ => h ⟨v, ok⟩)

theorem rejected_iff (s : Star) (u : Use) (f : Frame) :
    derive s u f = [] ↔ ¬ (f.valid ∧ accepts s u) := by
  have ne : inventory s ≠ [] := by cases s <;> decide
  rw [derive_eq]
  split <;> simp_all

/-- Compose the earlier root and locus analysis with both case checks. -/
def fromPus (d : B037.Denotation) (r : B037.Role) (f : Frame) : List Path :=
  (rootOfPusya d r).toList.flatMap fun s => derive s .descriptive f

-- connects: Panini.Batch.B037 | Panini.Batch.B072 | pus_to_period | A genuine kyap lunar mansion licenses the instrumental aṇ feeding the night pauṣī.
-- connects: Panini.Batch.B037 | Panini.Batch.B073 | pus_to_period | Through pauṣī, the locus and full-moon conditions are jointly necessary and sufficient for this pauṣa derivation.
theorem pus_to_period (d : B037.Denotation) (r : B037.Role) (f : Frame) :
    fromPus d r f = [⟨⟨.keep .«aṇ», "pauṣī"⟩, .«aṇ», "pauṣa"⟩] ↔
      d = .nakshatra ∧ r = .locus ∧ f.valid := by
  have h : rootOfPusya d r =
      if d = .nakshatra ∧ r = .locus then some .pusya else none := by
    cases d <;> cases r <;> decide
  unfold fromPus
  rw [h]
  split
  · next hd =>
    change derive .pusya .descriptive f ++ [] = _ ↔ _
    rw [List.append_nil, derive_eq, hd.1, hd.2]
    by_cases ok : f.valid
    · simp only [ok, true_and, and_true]
      exact iff_of_true rfl trivial
    · simp [ok]
  · next hd =>
    exact iff_of_false (by simp) (fun ⟨x, y, _⟩ => hd ⟨x, y⟩)

/-! ## Inverse and inflection

Normalizing to the named first reading and an ordinary month supplies
one representative of every supported stem. The index uses the forward
procedure itself. The inversion theorem below quantifies over all
accepted inputs, including descriptive first readings. -/

def stars : List Star := [.pusya, .magha, .krttika, .sravana, .asvattha]

def analyze (w : String) : List (Star × B073.Affix) :=
  stars.flatMap fun s =>
    ((derive s .name {}).filter fun p => p.stem == w).map fun p => (s, p.outer)

theorem analyze_iff (s : Star) (a : B073.Affix) (w : String) :
    (s, a) ∈ analyze w ↔ (a, w) ∈ inventory s := by
  simp only [analyze, List.mem_flatMap, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨t, _, p, ⟨hp, he⟩, eq⟩
    cases eq
    rw [← he]
    exact ((derive_iff ..).mp hp).2.2.2
  · intro h
    have mem : s ∈ stars := by cases s <;> decide
    have good : accepts s .name = true := by cases s <;> decide
    exact ⟨s, mem, ⟨record s .name, a, w⟩, ⟨(derive_iff ..).mpr
      ⟨by decide, good, rfl, h⟩, rfl⟩, rfl⟩

theorem recover {s : Star} {u : Use} {f : Frame} {p : Path} (h : p ∈ derive s u f) :
    analyze p.stem = [(s, p.outer)] ∧
    ∀ t, p ∈ derive s u {f with interval := t} ↔
      t = .halfMonth ∨ t = .month ∨ t = .year := by
  obtain ⟨⟨hc, hf, hm, _, hn⟩, ha, hr, hi⟩ := (derive_iff ..).mp h
  constructor
  · have all : ∀ q ∈ inventory s, analyze q.2 = [(s, q.1)] := by
      cases s <;> decide
    exact all (p.outer, p.stem) hi
  · intro t
    simp [derive_iff, Frame.valid, hc, hf, hm, hn, ha, hr, hi, B073.calendar_iff]

def atPause (s : Star) (u : Use) (f : Frame) : List String :=
  (derive s u f).flatMap fun p =>
    (Grammar.Paradigm.derive? p.stem .masc .nom 1).getD []

-- connects: Panini.Batch.B073 | Panini.Grammar.Paradigm | pause_eq | All supported calendar stems pass the short-a parser and yield exactly one masculine nominative at pause.
-- connects: Panini.Batch.B200 | Panini.Grammar.Paradigm | pause_eq | Both consonant variants survive inflection with no additional ambiguity in this cell.
theorem pause_eq (s : Star) (u : Use) (f : Frame) :
    atPause s u f = (derive s u f).map fun p => p.stem ++ "ḥ" := by
  unfold atPause
  rw [derive_eq]
  split
  · cases s <;> rfl
  · rfl

example :
    atPause .pusya .descriptive {} = ["pauṣaḥ"] ∧
    atPause .magha .descriptive {interval := .year} = ["māghaḥ"] ∧
    atPause .sravana .name {} = ["śrāvaṇaḥ", "śrāvaṇikaḥ"] ∧
    atPause .asvattha .name {} = ["āśvatthikaḥ"] ∧
    atPause .krttika .descriptive {} =
      ["kārttikaḥ", "kārtikaḥ", "kārttikikaḥ", "kārtikikaḥ"] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

example :
    derive .pusya .descriptive {fullMoon := false} = [] ∧
    derive .krttika .descriptive {starCase := .genitive} = [] ∧
    derive .pusya .descriptive {moonCase := .loc} = [] ∧
    derive .magha .name {interval := .tenNights} = [] ∧
    derive .magha .name {interval := .wageMonth} = [] ∧
    derive .asvattha .name {conventional := false} = [] ∧
    derive .sravana .descriptive {} = [] ∧
    analyze "āśvattha" = [] := by decide

end Panini.Derivation.NamedRelation
