import Panini.Whole.Pass
import Panini.Certified.MeasuresOfTime
import Panini.Certified.TemporalScope

/-!
# From a governed period to the surviving taddhita alternatives

Ordinary speech, the completion and four duration senses of 5.1.79–80.
The input carries an independently parsed time head, its actual use as
a time term, case, and either a bare stem or a licensed dvigu. A present
numeral is its canonical first member (in particular ṣaṣ for six).
No number parsing, prior luk, other compounds, Vedic alternatives, crop,
task or vow senses (90–94), or post-derivational inflection. As in
MeasuresOfTime, the other-head tag excludes the dedicated lexical heads.

* [Kāśikā 5.1.78–89](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/).
  At 85 include the alternative extending samā to completion. At 86
  numeral compounds inherit the lexical offer before optionality.
* [Bālamanoramā at 84](https://sanskritvidya.com/panini/5/1/84).
  Use the certified bhūta restriction. In particular a six-month hire
  retains the regular ṭhañ, unlike B099's wider reading in timePlans.
* [Nyāsa and Padamañjarī at 89](https://sanskritvidya.com/panini/5/1/89).
  Only elapsed sentient varṣa compounds require loss. Both underlying
  sources of luk survive as distinct histories.

All answers include the technical affix. The optional spelling field
covers just the elapsed six-month stems in 83–84, using B099.sixStem.
-/

namespace Panini.Whole.TimeUnit

open Certified Certified.MeasuresOfTime.Time
open Batch.B099 (Frame Vibhakti Plan regular optionalKha sixStem)

structure Input where
  head : Head
  number : Option String
  frame : Frame
  source : Vibhakti
  temporal : Bool := true

def inherited (x : Input) : Bool :=
  let pos := match x.frame with
    | .accomplished => 79
    | .during _ => 80
  CompoundGender.check TemporalScope.temporal
    ⟨⟨pos, .ordinary, x.temporal⟩, .needTime true⟩

theorem inherited_iff (x : Input) : inherited x = true ↔ x.temporal = true := by
  have a : 79 ∈ List.range' 79 16 := by decide
  have b : 80 ∈ List.range' 79 16 := by decide
  cases f : x.frame <;>
    simp [inherited, f, TemporalScope.exactTime.iff_spec, TemporalScope.Temporal, a, b]

def origin : Option String → Origin
  | none => .direct
  | some n => .dvigu n

def ask (x : Input) (p : Plan) : Query :=
  ⟨x.head, x.source, .core x.frame, p, inherited x, origin x.number, false⟩

/-- The ordinary grant gates every specialization, even where it will
eventually be replaced or obligatorily elided. -/
def admitted (x : Input) :=
  let q := ask x (.overt .thanj)
  offer completion regular q || offer (fun r => !completion r) regular q

def Governed (x : Input) : Prop :=
  x.temporal = true ∧
    ((x.frame = .accomplished ∧ x.source = .instr) ∨
     ((∃ s, x.frame = .during s) ∧ x.source = .acc))

theorem core_governed (x : Input) (p : Plan) : Core (ask x p) ↔ Governed x := by
  cases f : x.frame with
  | accomplished => simp [Core, Complete, Duration, ask, inherited_iff, Governed, f]
  | during s => cases s <;> simp [Core, Complete, Duration, ask, inherited_iff, Governed, f]

theorem admission (x : Input) : admitted x = true ↔ Governed x := by
  rw [← core_governed x (.overt .thanj)]
  simp only [admitted, Bool.or_eq_true, exactCompletion.iff_spec, exactDuration.iff_spec,
    Core, and_or_left, and_true, show (ask x (.overt .thanj)).proposal = .overt .thanj from rfl]

abbrev Past (a : Bool) (f : Frame) : Prop :=
  f = .during (.elapsed a true) ∨ f = .during (.elapsed a false)

abbrev Alive (f : Frame) : Prop :=
  f = .during (.elapsed true true) ∨ f = .during (.elapsed false true)

private theorem past_iff (x : Input) (h : Governed x) (a : Bool) (p : Plan) :
    Elapsed a (ask x p) ↔ Past a x.frame := by
  constructor
  · rintro ⟨_, _, s, e⟩
    have t : x.frame = .during (.elapsed a s) := Sense.core.inj e
    cases s
    · exact .inr t
    · exact .inl t
  · intro e
    have source : x.source = .acc := by
      rcases h.2 with ⟨hf, _⟩ | ⟨_, hs⟩
      · simp [Past, hf] at e
      · exact hs
    refine ⟨(inherited_iff x).mpr h.1, source, ?_⟩
    rcases e with e | e
    · exact ⟨true, congrArg Sense.core e⟩
    · exact ⟨false, congrArg Sense.core e⟩

private theorem alive_iff (x : Input) (h : Governed x) (p : Plan) :
    Sentient (ask x p) ↔ Alive x.frame := by
  constructor
  · rintro ⟨_, _, a, e⟩
    have t : x.frame = .during (.elapsed a true) := Sense.core.inj e
    cases a
    · exact .inr t
    · exact .inl t
  · intro e
    have source : x.source = .acc := by
      rcases h.2 with ⟨hf, _⟩ | ⟨_, hs⟩
      · simp [Alive, hf] at e
      · exact hs
    refine ⟨(inherited_iff x).mpr h.1, source, ?_⟩
    rcases e with e | e
    · exact ⟨true, congrArg Sense.core e⟩
    · exact ⟨false, congrArg Sense.core e⟩

private theorem named (n : Option String) : Named (origin n) := by
  cases n <;> simp [Named, origin]

private theorem counted (n : Option String) : Dvigu (origin n) ↔ n ≠ none := by
  cases n <;> simp [Dvigu, origin]

private theorem six_count (n : Option String) :
    origin n = .dvigu "ṣaṣ" ↔ n = some "ṣaṣ" := by
  cases n <;> simp [origin]

/-- Priority is by applicability to the whole input. Failure of one
candidate must never let that same candidate through from a lower grant. -/
def prefer (x : Input) (test : Query → Bool) (options fallback : List Plan) :=
  let allowed := options.filter (fun p => test (ask x p))
  if allowed = [] then fallback else allowed

private theorem prefer_eq {x : Input} {test : Query → Bool} {opts rest lower : List Plan}
    {g : Prop} [Decidable g] (hne : opts ≠ [])
    (localRule : ∀ p, test (ask x p) = true ↔ g ∧ p ∈ opts)
    (prior : rest = lower) :
    prefer x test opts rest = if g then opts else lower := by
  subst lower
  unfold prefer
  by_cases h : g
  · have e : opts.filter (fun p => test (ask x p)) = opts :=
      List.filter_eq_self.mpr fun p hp => (localRule p).mpr ⟨h, hp⟩
    simp only [e, if_neg hne, if_pos h]
  · have e : opts.filter (fun p => test (ask x p)) = [] :=
      List.filter_eq_nil_iff.mpr fun p _ t => h ((localRule p).mp t).1
    simp [e, h]

def month (x : Input) : List Plan :=
  prefer x (offer (months false six) (sixOptions false)) [.overt .than, .overt .nyat] <|
  prefer x (offer (months true six) (sixOptions true)) [.overt .yap, .overt .nyat, .overt .thanj] <|
  prefer x (offer (months true (fun o => o.number.isSome)) ⟨.yap, []⟩) [.overt .yap] <|
  prefer x (offer (months true Origin.lookup) ⟨.yat, [.khanj]⟩)
    [.overt .yat, .overt .khanj] [.overt .thanj]

def year (x : Input) : List Plan :=
  prefer x (offer (byUnit [.sama]) optionalKha) [.overt .kha, .overt .thanj] <|
  prefer x (offer simpleYear ⟨.kha, []⟩) [.overt .kha] [.overt .thanj]

def rains (x : Input) : List Plan :=
  prefer x (grant living optionalKha .omit) [.luk .kha, .luk .thanj] <|
  prefer x (grant (byUnit [.varsa]) optionalKha .either)
    [.overt .kha, .overt .thanj, .luk .kha, .luk .thanj] [.overt .thanj]

def further (x : Input) : List Plan :=
  prefer x (offer (byUnit [.ratri, .ahan, .vatsara (some "sam")]) optionalKha)
    [.overt .kha, .overt .thanj] [.overt .thanj]

def specialize (x : Input) : List Plan :=
  match x.head with
  | .masa => month x
  | .sama => year x
  | .varsa => rains x
  | _ => further x

def plans (x : Input) := if admitted x then specialize x else []

/-! The independent criterion describes the terminal alternatives directly
by meaning, compound structure and lexical head. It does not search for
a first nonempty prescription. -/

def MonthChoice (x : Input) (p : Plan) : Prop :=
  if Past true x.frame then
    if x.number = none then p = .overt .yat ∨ p = .overt .khanj
    else p = .overt .yap ∨
      (x.number = some "ṣaṣ" ∧ (p = .overt .nyat ∨ p = .overt .thanj))
  else if x.number = some "ṣaṣ" ∧ Past false x.frame then
    p = .overt .than ∨ p = .overt .nyat
  else p = .overt .thanj

abbrev Extra (h : Head) := h = .ratri ∨ h = .ahan ∨ h = .vatsara (some "sam")

def Licensed (x : Input) (p : Plan) : Prop :=
  match x.head with
  | .masa => MonthChoice x p
  | .sama => p = .overt .kha ∨ (x.number ≠ none ∧ p = .overt .thanj)
  | .varsa =>
    if x.number = none then p = .overt .thanj
    else EitherLoss p ∨ (¬Alive x.frame ∧ EitherSuffix p)
  | _ => (Extra x.head ∧ x.number ≠ none ∧ p = .overt .kha) ∨ p = .overt .thanj

private theorem month_eq (x : Input) (h : Governed x) (m : x.head = .masa) :
    month x =
      if Past false x.frame ∧ x.number = some "ṣaṣ" then [.overt .than, .overt .nyat]
      else if Past true x.frame ∧ x.number = some "ṣaṣ" then [.overt .yap, .overt .nyat, .overt .thanj]
      else if Past true x.frame ∧ x.number ≠ none then [.overt .yap]
      else if Past true x.frame then [.overt .yat, .overt .khanj]
      else [.overt .thanj] := by
  unfold month
  refine prefer_eq (by decide) ?_ ?_
  · intro p
    rw [exactSixDuration.iff_spec, past_iff x h]
    simp [ask, m, six_count, and_assoc]
  refine prefer_eq (by decide) ?_ ?_
  · intro p
    rw [exactSixAge.iff_spec, past_iff x h]
    simp [ask, m, six_count, and_assoc]
  refine prefer_eq (by decide) ?_ ?_
  · intro p
    rw [exactMonthCount.iff_spec, past_iff x h]
    simp [ask, m, counted, and_assoc]
  refine prefer_eq (by decide) ?_ rfl
  intro p
  rw [exactMonth.iff_spec, past_iff x h]
  simp [ask, m, named]

theorem month_choice (x : Input) (h : Governed x) (m : x.head = .masa) (p : Plan) :
    p ∈ month x ↔ MonthChoice x p := by
  rw [month_eq x h m]
  by_cases a : Past true x.frame
  · have na : ¬Past false x.frame := by
      rcases a with e | e <;> simp [Past, e]
    cases e : x.number with
    | none => simp [MonthChoice, a, na, e]
    | some n => by_cases s : n = "ṣaṣ" <;> simp [MonthChoice, a, na, e, s]
  · by_cases b : Past false x.frame <;> by_cases s : x.number = some "ṣaṣ" <;>
      simp [MonthChoice, a, b, s]

private theorem year_eq (x : Input) (h : Governed x) :
    year x = if x.number ≠ none ∧ x.head = .sama then [.overt .kha, .overt .thanj]
      else if x.head = .sama then [.overt .kha] else [.overt .thanj] := by
  unfold year
  refine prefer_eq (by decide) ?_ ?_
  · intro p
    rw [exactYearCount.iff_spec, core_governed]
    simp [ask, h, counted, EitherSuffix, and_assoc]
  refine prefer_eq (by decide) ?_ rfl
  intro p
  rw [exactYear.iff_spec, core_governed]
  simp [ask, h, named]

private theorem rains_eq (x : Input) (h : Governed x) (m : x.head = .varsa) :
    rains x = if Alive x.frame ∧ x.number ≠ none then [.luk .kha, .luk .thanj]
      else if x.number ≠ none then [.overt .kha, .overt .thanj, .luk .kha, .luk .thanj]
      else [.overt .thanj] := by
  unfold rains
  refine prefer_eq (by decide) ?_ ?_
  · intro p
    rw [exactSentient.iff_spec, alive_iff x h]
    simp [ask, m, counted, EitherLoss, and_assoc]
  refine prefer_eq (by decide) ?_ rfl
  intro p
  rw [exactVarsa.iff_spec, core_governed]
  simp [ask, h, m, counted, EitherSuffix, EitherLoss, or_assoc]

private theorem further_eq (x : Input) (h : Governed x) :
    further x = if x.number ≠ none ∧ Extra x.head then [.overt .kha, .overt .thanj]
      else [.overt .thanj] := by
  unfold further
  refine prefer_eq (by decide) ?_ rfl
  intro p
  rw [exactThreeUnits.iff_spec, core_governed]
  simp [ask, h, counted, EitherSuffix, Extra, and_assoc]

private theorem further_iff (x : Input) (h : Governed x) (p : Plan) :
    p ∈ further x ↔ (Extra x.head ∧ x.number ≠ none ∧ p = .overt .kha) ∨ p = .overt .thanj := by
  rw [further_eq x h]
  by_cases n : x.number = none <;> by_cases s : Extra x.head <;> simp [n, s]

theorem selection (x : Input) (h : Governed x) (p : Plan) :
    p ∈ specialize x ↔ Licensed x p := by
  unfold specialize Licensed
  cases m : x.head with
  | masa => exact month_choice x h m p
  | sama =>
    rw [year_eq x h]
    by_cases n : x.number = none <;> simp [n, m]
  | varsa =>
    rw [rains_eq x h m]
    by_cases n : x.number = none <;> by_cases s : Alive x.frame <;>
      simp [n, s, EitherLoss, EitherSuffix, or_assoc, or_comm, or_left_comm]
  | _ => simpa only [m] using further_iff x h p

-- connects: Panini.Certified.TemporalScope | Panini.Certified.MeasuresOfTime | plans_iff | Apply the time heading to the governing paraphrase, then resolve the whole month and year menus with number, age and obligatory loss.
theorem plans_iff (x : Input) (p : Plan) : p ∈ plans x ↔ Governed x ∧ Licensed x p := by
  rw [plans, List.mem_ite_nil_right, admission]
  exact and_congr_right fun h => selection x h p

/-! Termination follows by construction. The longest branch has four
finite filters (2 + 3 + 1 + 2 candidates) and one final map. A fallback
is replaced wholesale, so the largest single branch bounds the result. -/
private abbrev Small (l : List Plan) := l ≠ [] ∧ l.length ≤ 4 ∧ l.Nodup

private theorem prefer_small {x : Input} {test : Query → Bool} {l r : List Plan}
    (left : l.length ≤ 4 ∧ l.Nodup) (right : Small r) : Small (prefer x test l r) := by
  unfold prefer
  dsimp only
  split
  · exact right
  · next h =>
    exact ⟨h, Nat.le_trans (List.length_filter_le _ _) left.1,
      List.Nodup.sublist List.filter_sublist left.2⟩

private theorem small (x : Input) : Small (specialize x) := by
  unfold specialize month year rains further
  split <;> repeat' first | apply prefer_small | decide

theorem capacity (x : Input) : (plans x).length ≤ 4 ∧ (plans x).Nodup := by
  unfold plans
  split
  · exact (small x).2
  · decide

theorem productive (x : Input) : plans x ≠ [] ↔ Governed x := by
  rw [plans, ← admission]
  split
  · next h => exact iff_of_true (small x).1 h
  · next h => exact iff_of_false (by simp) h

abbrev Spellable (x : Input) :=
  x.head = .masa ∧ x.number = some "ṣaṣ" ∧ (Past true x.frame ∨ Past false x.frame)

def printStem (x : Input) (p : Plan) :=
  if Spellable x then sixStem p else none

def Spelling (x : Input) (p : Plan) (w : Option String) : Prop :=
  if Spellable x then
    match p with
    | .overt .yap => w = some "ṣaṇmāsya"
    | .overt .nyat => w = some "ṣāṇmāsya"
    | .overt .thanj => w = some "ṣāṇmāsika"
    | .overt .than => w = some "ṣaṇmāsika"
    | _ => w = none
  else w = none

theorem print_iff (x : Input) (p : Plan) (w : Option String) :
    w = printStem x p ↔ Spelling x p w := by
  unfold Spelling printStem
  split
  · cases p with
    | overt a => cases a <;> rfl
    | _ => rfl
  · rfl

def run (x : Input) := (plans x).map (fun p => (p, printStem x p))

-- connects: Panini.Certified.MeasuresOfTime | Panini.Batch.B099 | sound_complete | The effective affix after semantic and numeral competition supplies the strengthening and ending of the six-month stem.
theorem sound_complete (x : Input) (p : Plan) (w : Option String) :
    (p, w) ∈ run x ↔ Governed x ∧ Licensed x p ∧ Spelling x p w := by
  simp only [run, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨q, h, rfl, rfl⟩
    exact ⟨((plans_iff x q).mp h).1, ((plans_iff x q).mp h).2, (print_iff x q _).mp rfl⟩
  · rintro ⟨h, hp, hw⟩
    exact ⟨p, (plans_iff x p).mpr ⟨h, hp⟩, rfl, ((print_iff x p w).mpr hw).symm⟩

def derivation : Pass Input Plan (Option String) where
  accepts := Governed
  allows x p w := Governed x ∧ Licensed x p ∧ Spelling x p w
  run := run
  checked := sound_complete
  progress := by
    intro x
    constructor
    · intro h
      obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ ((productive x).mpr h)
      exact ⟨p, printStem x p, h, ((plans_iff x p).mp hp).2, (print_iff x p _).mp rfl⟩
    · rintro ⟨_, _, h, _⟩
      exact h

theorem progress (x : Input) : Governed x ↔ run x ≠ [] := derivation.productive x

theorem bound (x : Input) : (run x).length ≤ 4 := by
  rw [run, List.length_map]
  exact (capacity x).1

/-- Inversion forgets the technical trace. Only ṣāṇmāsya can serve
both age and non-age among the four distinct spelled stems. -/
theorem readback (x : Input) (w : String) :
    some w ∈ derivation.outputs x ↔
      Governed x ∧ x.head = .masa ∧ x.number = some "ṣaṣ" ∧
        ((Past true x.frame ∧ (w = "ṣaṇmāsya" ∨ w = "ṣāṇmāsya" ∨ w = "ṣāṇmāsika")) ∨
         (Past false x.frame ∧ (w = "ṣaṇmāsika" ∨ w = "ṣāṇmāsya"))) := by
  rw [Pass.realizes]
  change (∃ p, Governed x ∧ Licensed x p ∧ Spelling x p (some w)) ↔ _
  rw [exists_and_left]
  apply and_congr_right
  intro _
  by_cases spell : Spellable x
  · obtain ⟨m, n, e⟩ := spell
    rcases e with a | b
    · have b : ¬Past false x.frame := by
        rcases a with f | f <;> simp [Past, f]
      simp [Licensed, m, n, MonthChoice, a, b, Spelling, Spellable, or_and_right, exists_or]
    · have a : ¬Past true x.frame := by
        rcases b with f | f <;> simp [Past, f]
      simp [Licensed, m, n, MonthChoice, a, b, Spelling, Spellable, or_and_right, exists_or]
  · constructor
    · rintro ⟨_, _, e⟩
      simp [Spelling, spell] at e
    · rintro ⟨m, n, e⟩
      exact (spell ⟨m, n, e.imp And.left And.left⟩).elim

def sixMonths (f : Frame) : Input := ⟨.masa, some "ṣaṣ", f, .acc, true⟩

example : run (sixMonths (.during (.elapsed true true))) =
    [(.overt .yap, some "ṣaṇmāsya"), (.overt .nyat, some "ṣāṇmāsya"),
     (.overt .thanj, some "ṣāṇmāsika")] := by decide

example : run (sixMonths (.during (.elapsed false false))) =
    [(.overt .than, some "ṣaṇmāsika"), (.overt .nyat, some "ṣāṇmāsya")] := by decide

-- The lexical six alone cannot activate the elapsed rule.
example : run (sixMonths (.during .hired)) = [(.overt .thanj, none)] := by decide

example : plans {sixMonths (.during (.elapsed true true)) with number := some "tri"} =
    [.overt .yap] := by decide

example : plans {sixMonths (.during (.elapsed true true)) with number := none} =
    [.overt .yat, .overt .khanj] := by decide

-- Wrong case and a non-temporal use block even the specialized offer.
example : run {sixMonths (.during (.elapsed true true)) with source := .instr} = [] := by decide
example : run {sixMonths (.during (.elapsed true true)) with temporal := false} = [] := by decide

example : plans ⟨.sama, none, .accomplished, .instr, true⟩ = [.overt .kha] := by decide
example : plans ⟨.sama, some "dvi", .accomplished, .instr, true⟩ =
    [.overt .kha, .overt .thanj] := by decide

example : plans ⟨.varsa, some "dvi", .during (.elapsed false false), .acc, true⟩ =
    [.overt .kha, .overt .thanj, .luk .kha, .luk .thanj] := by decide
example : plans ⟨.varsa, some "dvi", .during (.elapsed false true), .acc, true⟩ =
    [.luk .kha, .luk .thanj] := by decide

end Panini.Whole.TimeUnit
