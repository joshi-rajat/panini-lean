import Panini.Certified.Tense
import Panini.Derivation.PerfectEndings
import Panini.Whole.Pass

/-!
# When a past report of knowing takes the endings of the present

Ordinary unprefixed adādi vid in the knowledge sense, agentive
parasmaipada, all nine slots, at pause. The caller supplies event
identities, perceived events, the targets of narrative sma, calendar
alternatives and an ordinary controller with at most one pronoun.
We consider an ongoing event without narrative sma or a wholly
pre-today past event. For the latter we take the synthetic option of
liṭ where available. Direct past without sma would call for another
tense and has no output here. Exclude recollection, ha, purā, replies,
questions, denial, prohibition, periphrastic forms, homonyms, accent,
external junction and Vedic variants.

PerfectEndings takes a series as input. Here the same past event and
the same agreement slot can have different series according to which
event sma qualifies. The shared ending alone cannot resolve them.
This is separate from PastContext's prohibitive māṅ with sma.

Kāśikā, 3.4.83, vid jñāne, madhyama singular of each laṭ list
(vettha, vetsi). Bālamanoramā there, synthetic forms following
vividuḥ (viveditha). These three forms agree with PerfectEndings.
The application of the two laṭ forms to a past report with sma below
is a prediction. Neither commentary lists those phrases for vid.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.83.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.82.htm

Kāśikā, initial explanations of 3.2.115 (parokṣa), 118 (explicit
liṭ exception), 119 (direct perception) and 123 (begun and ongoing).
The calendar uses the inclusive last occupied tick of Certified.Tense.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.115.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.118.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.119.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.123.htm
-/

namespace Panini.Whole.VidWitness
open Panini.Certified Panini.Batch Panini.Grammar
open Panini.Derivation.PerfectEndings

structure Input where
  event : Nat
  time : Tense.Calendar
  actor : Personal.Party
  pronoun : Option B018.Associate := none
  seen : List Nat := []
  sma : List Nat := []

inductive Origin where
  | lat | lit
  deriving DecidableEq

def family : Origin → Series
  | .lat => .knows
  | .lit => .knew

def scene (x : Input) (k : Tense.Sign) : Tense.Scene :=
  { time := x.time, root := .other 284, result := .give k, event := x.event,
    words := x.sma.map (·, .sma), perceptions := x.seen }

def exceptionApplies (x : Input) :=
  Tense.smaPresent false (scene x .lat) || Tense.smaPresent true (scene x .lat)

/-- A narrative particle linked elsewhere does not govern this verb.
A linked one is resolved before ordinary liṭ is considered. -/
def select (x : Input) : Option Origin :=
  if Tense.has (scene x .lat) .sma then
    if exceptionApplies x then some .lat else none
  else if Tense.ongoing (scene x .lat).toBase then some .lat
  else if Tense.perfect (scene x .lit) then some .lit else none

def Licensed (x : Input) : Origin → Prop
  | .lat => (Tense.Present x.time ∧ x.event ∉ x.sma) ∨
    (Tense.Earlier x.time ∧ x.event ∈ x.sma)
  | .lit => Tense.Earlier x.time ∧ x.event ∉ x.seen ∧ x.event ∉ x.sma

theorem link_iff (x : Input) :
    Tense.has (scene x .lat) .sma = true ↔ x.event ∈ x.sma := by
  rw [Tense.has_iff]
  simp [Tense.Word,scene]

theorem exception_iff (x : Input) :
    exceptionApplies x = true ↔ Tense.Earlier x.time ∧ x.event ∈ x.sma := by
  rw [exceptionApplies,Bool.or_eq_true,Tense.exactSmaIndirect.iff_spec,
    Tense.exactSmaDirect.iff_spec]
  by_cases h : x.event ∈ x.seen <;>
    simp [Tense.SmaIndirect,Tense.SmaDirect,Tense.Word,Tense.Indirect,scene,h,and_comm]

theorem disjoint (t : Tense.Calendar) (h : Tense.Present t) : ¬ Tense.Earlier t := by
  intro e
  have mem : t.first ∈ Tense.times t := List.mem_cons_self
  obtain ⟨f, hf, lt⟩ := e.1 t.first mem
  exact Nat.not_le_of_gt lt ((h t.first mem).2 f hf)

theorem select_iff (x : Input) (k : Origin) :
    select x = some k ↔ Licensed x k := by
  have ongoing : Tense.ongoing (scene x .lat).toBase = true ↔ Tense.Present x.time := by
    rw [Tense.exactPresent.iff_spec]
    simp [Tense.OngoingLaw,scene]
  have indirect : Tense.perfect (scene x .lit) = true ↔
      x.event ∉ x.seen ∧ Tense.Earlier x.time := by
    rw [Tense.exactPerfect.iff_spec]
    simp [Tense.PerfectLaw,Tense.Indirect,scene]
  by_cases l : x.event ∈ x.sma
  · by_cases e : Tense.Earlier x.time <;> cases k <;>
      simp [select,link_iff,exception_iff,Licensed,l,e]
  by_cases p : Tense.Present x.time
  · cases k <;> simp [select,link_iff,ongoing,Licensed,l,p,disjoint x.time p]
  by_cases e : Tense.Earlier x.time <;> by_cases d : x.event ∈ x.seen <;>
    cases k <;> simp [select,link_iff,ongoing,indirect,Licensed,l,p,e,d]

abbrev Trace := Origin × Personal.Agreement

def historyOf (x : Input) : Option Trace := do
  let k ← select x
  let a ← Personal.controller x.actor x.pronoun
  return (k,a)

def Fits (x : Input) (a : Personal.Agreement) :=
  a.person = B018.agree x.actor.id x.pronoun ∧ Personal.CountFits x.actor.count a.number

def Domain (x : Input) :=
  x.actor.count ≠ 0 ∧
    ((Tense.Present x.time ∧ x.event ∉ x.sma) ∨
     (Tense.Earlier x.time ∧ (x.event ∈ x.sma ∨ x.event ∉ x.seen)))

-- connects: Panini.Certified.Tense | Panini.Grammar.Personal | history_iff | Targeted narrative sma and time choose the series for the resolved controller.
theorem history_iff (x : Input) (k : Origin) (a : Personal.Agreement) :
    historyOf x = some (k,a) ↔ Licensed x k ∧ Fits x a := by
  obtain ⟨p,n⟩ := a
  rw [← select_iff,Fits,← Personal.controller_iff]
  cases h : select x <;> cases g : Personal.controller x.actor x.pronoun <;>
    simp [historyOf,h,g]

theorem has_history (x : Input) : Domain x ↔ ∃ t, historyOf x = some t := by
  have counted : x.actor.count ≠ 0 ↔ ∃ a, Fits x a := by
    rw [ne_eq,← Personal.controller_missing x.actor x.pronoun]
    have c (a : Personal.Agreement) : Fits x a ↔
        Personal.controller x.actor x.pronoun = some a :=
      (Personal.controller_iff x.actor x.pronoun a.person a.number).symm
    simp only [c]
    cases Personal.controller x.actor x.pronoun <;> simp
  rw [Domain,counted]
  constructor
  · rintro ⟨⟨a,ha⟩, h | ⟨e,l | d⟩⟩
    · exact ⟨(.lat,a),(history_iff ..).mpr ⟨Or.inl h,ha⟩⟩
    · exact ⟨(.lat,a),(history_iff ..).mpr ⟨Or.inr ⟨e,l⟩,ha⟩⟩
    · by_cases l : x.event ∈ x.sma
      · exact ⟨(.lat,a),(history_iff ..).mpr ⟨Or.inr ⟨e,l⟩,ha⟩⟩
      · exact ⟨(.lit,a),(history_iff ..).mpr ⟨⟨e,d,l⟩,ha⟩⟩
  · rintro ⟨⟨k,a⟩,h⟩
    obtain ⟨hk,ha⟩ := (history_iff ..).mp h
    refine ⟨⟨a,ha⟩,?_⟩
    cases k with
    | lat => exact Or.imp_right (fun p => ⟨p.1,.inl p.2⟩) hk
    | lit => exact .inr ⟨hk.1,.inr hk.2.1⟩

/-- The forward path uses the sound operations and pause conversion.
The criterion asks the reverse analyser for the same slot and origin. -/
def forms (t : Trace) := words (family t.1) (Personal.slot t.2)

def realize (x : Input) : List (Trace × String) :=
  (historyOf x).toList.flatMap fun t => (forms t).map (t, ·)

def Evidence (x : Input) (t : Trace) (w : String) :=
  Licensed x t.1 ∧ Fits x t.2 ∧ (family t.1,Personal.slot t.2) ∈ read w

-- connects: Panini.Certified.Tense | Panini.Derivation.PerfectEndings | trace_iff | A single past event can enter the borrowed or genuine perfect series according to the target of sma.
theorem trace_iff (x : Input) (t : Trace) (w : String) :
    (t,w) ∈ realize x ↔ Evidence x t w := by
  obtain ⟨k,a⟩ := t
  simp only [realize,List.mem_flatMap,Option.mem_toList,List.mem_map,Prod.mk.injEq,
    Evidence,read_iff]
  constructor
  · rintro ⟨_,h,_,hw,rfl,rfl⟩
    exact ⟨((history_iff ..).mp h).1,((history_iff ..).mp h).2,hw⟩
  · rintro ⟨hk,ha,hw⟩
    exact ⟨(k,a),(history_iff ..).mpr ⟨hk,ha⟩,w,hw,rfl,rfl⟩

theorem lengths (s : B061.Slot) :
    (words .knows s).length = 2 ∧ (words .knew s).length = 1 := by
  cases s <;> decide +kernel

theorem continues (x : Input) (t : Trace) (h : historyOf x = some t) :
    ∃ w, (t,w) ∈ realize x := by
  have ne : forms t ≠ [] := by
    intro eq
    have both := lengths (Personal.slot t.2)
    unfold forms at eq
    cases k : t.1 <;> rw [k,family] at eq
    · simp [eq] at both
    · simp [eq] at both
  obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ ne
  exact ⟨w,List.mem_flatMap.mpr ⟨t,Option.mem_toList.mpr h,List.mem_map.mpr ⟨w,hw,rfl⟩⟩⟩

def grammar : Pass Input Trace String where
  accepts := Domain
  allows := Evidence
  run := realize
  checked := trace_iff
  progress := by
    intro x
    rw [has_history]
    constructor
    · rintro ⟨t,h⟩
      obtain ⟨w,hw⟩ := continues x t h
      exact ⟨t,w,(trace_iff ..).mp hw⟩
    · rintro ⟨⟨k,a⟩,_,hk,ha,_⟩
      exact ⟨(k,a),(history_iff ..).mpr ⟨hk,ha⟩⟩

theorem progress (x : Input) : Domain x ↔ realize x ≠ [] := grammar.productive x

def run (x : Input) := grammar.outputs x

theorem surface_iff (x : Input) (w : String) :
    w ∈ run x ↔ ∃ k a, Licensed x k ∧ Fits x a ∧ (family k,Personal.slot a) ∈ read w := by
  rw [run,Pass.realizes]
  exact Prod.exists

theorem run_eq (x : Input) :
    run x = (historyOf x).toList.flatMap forms := by
  cases h : historyOf x <;> simp [run,Pass.outputs,grammar,realize,h,Function.comp_def]

/-- One finite scan of the evidence per local test, at most one
history, and at most two pause forms. No search loop or fuel limit. -/
theorem bounded (x : Input) : (run x).length ≤ 2 := by
  rw [run_eq]
  cases historyOf x with
  | none => simp
  | some t =>
    obtain ⟨k,a⟩ := t
    have b := lengths (Personal.slot a)
    cases k <;> simp [forms,family,b.1,b.2]

def attach (x : Input) : Input := {x with sma := x.event :: x.sma}

/-- Keep the whole report and its controller fixed. Changing the
particle link preserves the perfect-style steps in every cell while
making the two sets of licensed pause forms disjoint. -/
-- connects: Panini.Certified.Tense | Panini.Derivation.PerfectEndings | switch | The 3.2.118 override removes the genuine perfect even where its marked ending survives via 3.4.83.
theorem switch (x : Input) (a : Personal.Agreement)
    (e : Tense.Earlier x.time) (d : x.event ∉ x.seen) (l : x.event ∉ x.sma)
    (ha : Fits x a) :
    let s := Personal.slot a
    run x = words .knew s ∧ run (attach x) = words .knows s ∧
    (choose .knows s).drop 1 = choose .knew s ∧
    ∀ w ∈ run (attach x), w ∉ run x := by
  have first : historyOf x = some (.lit,a) := (history_iff ..).mpr ⟨⟨e,d,l⟩,ha⟩
  have last : historyOf (attach x) = some (.lat,a) :=
    (history_iff ..).mpr ⟨Or.inr ⟨e,List.mem_cons_self⟩,ha⟩
  rw [run_eq,run_eq,first,last]
  simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  exact ⟨rfl,rfl,different_origins (Personal.slot a)⟩

private def report : Input :=
  {event := 8, time := ⟨40,30,20,⟨22,some 2⟩,[]⟩, actor := ⟨5,1⟩,
   pronoun := some ⟨.yusmad,5,.spoken⟩}

/-- The sources attest the three individual forms. The assignment
to these particular reports, including the mislinked sma control,
is predicted. The fourth cell has the very same thal in both paths. -/
theorem checked_case :
    (choose .knows .madSg).drop 1 = choose .knew .madSg ∧
    (choose .knew .madSg).map (fun z => z.ending.citation) = ["thal"] ∧
    run {report with time := {report.time with first := ⟨35,none⟩}} = ["vetsi","vettha"] ∧
    run report = ["viveditha"] ∧
    run (attach report) = ["vetsi","vettha"] ∧
    run {report with sma := [7]} = ["viveditha"] := by decide +kernel

theorem controls :
    "vettha" ∉ run {report with sma := [7]} ∧
    "viveditha" ∉ run (attach report) ∧
    run {report with seen := [8]} = [] ∧
    run {attach report with seen := [8]} = ["vetsi","vettha"] ∧
    run {report with time := {report.time with more := [⟨31,some 1⟩]}} = [] ∧
    run {report with actor := ⟨5,0⟩} = [] := by decide +kernel

end Panini.Whole.VidWitness
