import Panini.Whole.PresentGrade
import Panini.Certified.Voices
import Panini.Certified.RemainingVoices
import Panini.Certified.Tense

/-!
# Kram from the expressed participant to the lengths and endings of laṭ

One resolved bhvādi kramu 'step' (Dhātupāṭha 1.545). This is the
1.3.38–43 part of 1.3.32–48. No other lexical entries, derivatives,
independent middle grants, later overrides, Vedic readings or compounds.
The input has zero or one attached upasarga from the inventory below.
All end in a vowel before k. The endpoint is an unaccented third singular
word before external sandhi. No parsing or lexical inference is attempted.

The event analysis supplies all intended dependents, including silent
objects, and the applicable sense tags. Absence of a special sense means
the ordinary reading. Participant keys distinguish the actor from the
objects. A request names the participant to express, never a voice or
an affix. Bhāva, karmakartṛ and reflexive identification are out of scope.
Acting on an object by itself does not make the form passive.

Kāśikā on 1.3.13,38–43,78. In 39 retain the bare case, in 40 use
the luminary restriction, and in 43 read aprāptavibhāṣā.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.43.htm
Kāśikā on the denotation of l and on yak, śap and optional śyan.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.69.htm
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.70.htm
For 7.3.76 see Kāśikā and Prakriyāsarvasva, especially yak in karman.
https://sanskritvidya.com/panini/7/3/76
For the paired forms in the agent construction see also
https://ashtadhyayi.com/dhatu/01.0545
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/meta/articles/bhAShA-pAkaH/nIlesha-sAraH/dhAtu-prayogaH/kram/
-/

namespace Panini.Whole.StrideVoice
open Batch Grammar Certified Derivation
open B018 (Pada)
open B008 (Phone oral)

inductive Preverb where
  | bare | upa | para | aa | vi | pra | ati
  deriving DecidableEq

def Preverb.key : Preverb → Option B016.Word
  | .bare => none
  | .upa => some .upa
  | .para => some .para
  | .aa => some .aang
  | .vi => some .vi
  | .pra => some .pra
  | .ati => some .ati

def Preverb.text : Preverb → String
  | .bare => ""
  | .upa => "upa"
  | .para => "parā"
  | .aa => "ā"
  | .vi => "vi"
  | .pra => "pra"
  | .ati => "ati"

structure Input where
  time : Tense.Calendar
  party : Personal.Party
  actor : Nat
  event : Nat
  pre : Preverb
  associate : Option B018.Associate := none
  senses : List (Nat × Voices.Meaning) := []
  luminaries : List Nat := []
  dependents : List (Nat × Nat × Voices.Role) := []

/-! ## The expressed participant -/

inductive Focus where
  | agent | patient
  deriving DecidableEq

def focus (x : Input) : Focus := if x.party.id = x.actor then .agent else .patient

def ObjectAt (x : Input) (i : Nat) := (x.event,i,Voices.Role.object) ∈ x.dependents

def objects (x : Input) :=
  x.dependents.filterMap fun (e,i,r) =>
    if e = x.event ∧ r = .object then some i else none

theorem objects_iff (x : Input) (i : Nat) :
    i ∈ objects x ↔ ObjectAt x i := by
  rw [objects,List.mem_filterMap]
  constructor
  · rintro ⟨⟨e,j,r⟩,m,h⟩
    dsimp only at h
    split at h
    · rename_i k
      obtain ⟨rfl,rfl⟩ := k
      cases Option.some.inj h
      exact m
    · contradiction
  · exact fun h => ⟨(x.event,i,.object),h,by simp⟩

def meaning (x : Input) : Absolutives.Assignment :=
  {affix := .lakara .lat, motion := true,
   valency := if (objects x).isEmpty then .objectUnintended else .objectIntended,
   result := if x.party.id = x.actor then .agent else
     if x.party.id ∈ objects x then .object else .other}

theorem expressed (x : Input) :
    Absolutives.finite (meaning x) = true ↔
      x.party.id = x.actor ∨ ObjectAt x x.party.id := by
  rw [Absolutives.exactFinite.iff_spec,← objects_iff]
  cases h : objects x with
  | nil =>
    by_cases a : x.party.id = x.actor <;>
      simp [Absolutives.FiniteSpec,Absolutives.Passive,meaning,h,a]
  | cons k ks =>
    by_cases a : x.party.id = x.actor <;> by_cases m : x.party.id ∈ k :: ks <;>
      simp only [Absolutives.FiniteSpec,Absolutives.Passive,meaning,h,a,m] <;> simp

def Domain (x : Input) :=
  Tense.Present x.time ∧ (x.party.id = x.actor ∨ ObjectAt x x.party.id) ∧
    Personal.controller x.party x.associate = some Eti.a

def admit (x : Input) :=
  Tense.ongoing {time := x.time, result := .give .lat} &&
  Absolutives.finite (meaning x) &&
  decide (Personal.controller x.party x.associate = some Eti.a)

theorem admit_iff (x : Input) : admit x = true ↔ Domain x := by
  simp [admit,Domain,expressed,Tense.exactPresent.iff_spec,Tense.OngoingLaw,and_assoc]

/-! ## Agent obligations, then the residual and the bare option

Only the agent branch uses this probe. It asks about the actual middle
cell even while deciding whether the active ending remains possible.
-/

def probe (x : Input) : Voices.Query :=
  {root := .kram, left := x.pre.key.toList.map Voices.Left.preverb, actor := x.actor,
   event := x.event, luminaries := x.luminaries, senses := x.senses,
   proposed := .ting (Agreement.make .atmane .prathama .eka).index}

theorem near (x : Input) (w : B016.Word) :
    Voices.Before (probe x) w ↔ x.pre.key = some w := by
  unfold Voices.Before
  change (∃ n ys, x.pre.key.toList.map Voices.Left.preverb =
    List.replicate n .augment ++ .preverb w :: ys) ↔ _
  constructor
  · rintro ⟨n,ys,h⟩
    cases hpre : x.pre.key <;> cases n <;>
      simp [hpre,List.replicate_succ] at h
    exact congrArg some h.1
  · intro h
    exact ⟨0,[],by simp [h]⟩

theorem bare (x : Input) :
    (¬ ∃ w, Voices.Before (probe x) w) ↔ x.pre = .bare := by
  simp only [near]
  cases x.pre <;> simp [Preverb.key]

def Sense (x : Input) (s : Voices.Meaning) := (x.event,s) ∈ x.senses

def Special (x : Input) :=
  Sense x .freeCourse ∨ Sense x .enthusiasm ∨ Sense x .expansion

def Required (x : Input) :=
  (Special x ∧ (x.pre = .bare ∨ x.pre.key = some .upa ∨ x.pre.key = some .para)) ∨
  (x.pre.key = some .aang ∧ x.actor ∈ x.luminaries ∧ Sense x .rise) ∨
  (x.pre.key = some .vi ∧ Sense x .stride) ∨
  ((x.pre.key = some .pra ∨ x.pre.key = some .upa) ∧ Sense x .begin)

def mandatory (x : Input) :=
  Voices.retain (probe x) || Voices.run Voices.sunrise (probe x) ||
    Voices.run Voices.striding (probe x) || Voices.run Voices.start (probe x)

theorem mandatory_iff (x : Input) :
    mandatory x = true ↔ Required x := by
  have g : Voices.Grant (probe x) := ⟨rfl,.inl ⟨9,rfl,by decide⟩⟩
  have r : (probe x).root = .kram := rfl
  simp only [mandatory,Bool.or_eq_true,Voices.exactRetention.iff_spec,
    Voices.exactRising.iff_spec,Voices.exactStride.iff_spec,Voices.exactStart.iff_spec,
    Voices.Retained,Voices.Movement,Voices.LuminaryRising,Voices.FootMotion,
    Voices.Inception,bare,g,r,true_and,or_assoc,Required]
  simp only [near]
  rfl

theorem optional_iff (x : Input) :
    Voices.permit (probe x) = true ↔ x.pre = .bare ∧ ¬ Special x := by
  rw [Voices.exactOptions.iff_spec,Voices.OptionalKram,
    and_iff_left (Or.inl ⟨_,rfl⟩),Voices.OpenKram,bare]
  exact ⟨fun h => h.2.2, fun h => ⟨rfl,rfl,h⟩⟩

/-- A single effective middle obligation suffices for residue testing.
An optional grant is never entered as a mandatory reason. -/
def residual (x : Input) : RemainingVoices.Residual :=
  ⟨{occurrence := x.event, facts := [],
    grounds := if mandatory x then [⟨x.event,1,.atmane,[]⟩] else []},
   {member := .ting (Agreement.make .parasmai .prathama .eka).index}⟩

-- connects: Panini.Certified.Voices | Panini.Certified.RemainingVoices | residual_iff | Only the retained or independently required kram middle removes the active ending from the agent residue.
theorem residual_iff (x : Input) :
    RemainingVoices.defaultRun (residual x) = true ↔ ¬ Required x := by
  have t : RemainingVoices.acceptP (residual x).test :=
    ⟨rfl,rfl,.inl ⟨0,rfl,by decide⟩⟩
  rw [RemainingVoices.exactResidual.iff_spec,RemainingVoices.defaultSpec,
    and_iff_left t,← mandatory_iff]
  cases h : mandatory x <;> simp [RemainingVoices.valid,residual,h]

def nonAgent : ItMarkers.RoleSelection :=
  ⟨.karman,⟨.finite ⟨.prathama,.singular⟩,.tang .ta⟩⟩

theorem patient_middle : ItMarkers.nonAgent nonAgent = true :=
  (ItMarkers.exactNonAgent.iff_spec _).mpr ⟨.inr (.inl rfl),.inr ⟨.ta,rfl,rfl⟩⟩

def series (x : Input) : List Pada :=
  match focus x with
  | .patient => if ItMarkers.nonAgent nonAgent then [.atmane] else []
  | .agent =>
    if RemainingVoices.defaultRun (residual x) then
      if Voices.permit (probe x) then [.parasmai,.atmane] else [.parasmai]
    else [.atmane]

def Permitted (x : Input) (p : Pada) : Prop :=
  match focus x, p with
  | .patient, p => p = Pada.atmane
  | .agent, .parasmai => ¬ Required x
  | .agent, .atmane => Required x ∨ x.pre = Preverb.bare

theorem series_iff (x : Input) (p : Pada) : p ∈ series x ↔ Permitted x p := by
  cases f : focus x with
  | patient => simp [series,Permitted,f,patient_middle]
  | agent =>
    simp only [series,f]
    by_cases h : Required x
    · rw [if_neg (mt (residual_iff x).mp (fun n => n h))]
      cases p <;> simp [Permitted,f,h]
    · have b : Voices.permit (probe x) = true ↔ x.pre = .bare := by
        rw [optional_iff]
        exact ⟨And.left,fun a => ⟨a,fun s => h (.inl ⟨s,.inl a⟩)⟩⟩
      rw [if_pos ((residual_iff x).mpr h)]
      split
      · rename_i y
        cases p <;> simp [Permitted,f,h,b.mp y]
      · rename_i n
        cases p <;> simp [Permitted,f,h,mt b.mpr n]

/-! ## Choice of formative and stem length -/

inductive Sign where
  | syan | sap | yak
  deriving DecidableEq

def Sign.mark : Sign → PastStems.Marker
  | .syan => .syan
  | .sap => .sap
  | .yak => .yak

def frame (x : Input) (p : Pada) : PastStems.Input :=
  {root := .lex "kramu.step", form := .vocalized [.c "k",.c "r"] .a ["m"],
   preverbs := x.pre.key.toList.map fun _ => x.pre.text,
   meaning := if focus x = .agent then .agent else .object, current := none,
   next := .other (Agreement.make p .prathama .eka).citation,
   sarva := Absolutives.assigns (Nitya.cover p) .sarvadhatuka}

def license (x : Input) (p : Pada) (s : Sign) :=
  let q := PastStems.trial (frame x p) s.mark
  PastStems.run PastStems.shineGroup q || PastStems.run PastStems.yak q

def Suitable (f : Focus) (s : Sign) :=
  (f = .agent ∧ (s = .syan ∨ s = .sap)) ∨ (f = .patient ∧ s = .yak)

-- connects: Panini.Certified.Absolutives | Panini.Certified.PastStems | license_iff | The classified ending licenses both agent signs or just yak, according to the participant expressed by laṭ.
theorem license_iff (x : Input) (p : Pada) (s : Sign) :
    license x p s = true ↔ Suitable (focus x) s := by
  have sv : Absolutives.assigns (Nitya.cover p) .sarvadhatuka = true :=
    (Absolutives.exactSarva.iff_spec _).mpr ⟨rfl,.inl ⟨_,_,rfl⟩,rfl⟩
  have gives (m : PastStems.Marker) :
      PastStems.Gives (PastStems.trial (frame x p) s.mark) m ↔ s.mark = m := by
    simp [PastStems.Gives,PastStems.StringAt,PastStems.trial,PastStems.execute,PastStems.shape]
  simp only [license,Bool.or_eq_true,PastStems.exactShineGroup.iff_spec,
    PastStems.exactYak.iff_spec,PastStems.ShineGroup,PastStems.Yak,gives]
  simp only [PastStems.Stem,PastStems.Vacant,PastStems.Agent,PastStems.ActionOrObject,
    PastStems.trial,frame,sv]
  cases focus x <;> cases s <;> simp [Sign.mark,Suitable]

def signs (x : Input) (p : Pada) := [Sign.syan,.sap,.yak].filter (license x p)

theorem signs_iff (x : Input) (p : Pada) (s : Sign) :
    s ∈ signs x p ↔ Suitable (focus x) s := by
  have allSigns : s ∈ [Sign.syan,.sap,.yak] := by cases s <;> simp
  rw [signs,List.mem_filter,and_iff_right allSigns,license_iff]

def log : Sign → Markers.Log
  | .sap => Nitya.theme
  | .syan => Markers.parse (.affix false false)
      [.c .sh,.c .y,oral .a,.c (.stop .dental .nasal)]
  | .yak => Markers.parse (.affix false false)
      [.c .y,oral .a,.c (.stop .velar .voiceless)]

def grade (p : Pada) (s : Sign) : RootGrades.Marked :=
  {root := .kram, affix := PresentGrade.initial (log s),
   pada := if p = .parasmai then .active else .middle, result := "krAm".toList}

-- connects: Panini.Whole.PresentGrade | Panini.Certified.RootGrades | long_iff | Test the deleted initial of the selected sign and the pada beyond it even when śyan and yak have the same audible body.
theorem long_iff (p : Pada) (s : Sign) :
    RootGrades.kramRun (grade p s) = true ↔ p = .parasmai ∧ s ≠ .yak := by
  rw [RootGrades.exactKram.iff_spec]
  have sh : RootGrades.ShMarked (PresentGrade.initial (log s)) ↔ s ≠ .yak := by
    cases s <;> unfold RootGrades.ShMarked <;> decide
  simp only [RootGrades.Kram,grade,sh]
  cases p <;> simp

def render (x : Input) (p : Pada) (s : Sign) :=
  x.pre.text ++ (if RootGrades.kramRun (grade p s) then "krām" else "kram") ++
    PresentGrade.body (log s) ++ Markers.endingText p (Personal.slot Eti.a)

def Form (x : Input) (p : Pada) (s : Sign) (w : String) :=
  w = x.pre.text ++ (if p = .parasmai ∧ s ≠ .yak then "krām" else "kram") ++
    (if s = .sap then "a" else "ya") ++ (if p = .parasmai then "ti" else "te")

theorem render_iff (x : Input) (p : Pada) (s : Sign) (w : String) :
    render x p s = w ↔ Form x p s w := by
  have body : PresentGrade.body (log s) = if s = .sap then "a" else "ya" := by
    cases s <;> rfl
  have suffix : (Personal.realize .lat Eti.a p).ending =
      if p = .parasmai then "ti" else "te" := by cases p <;> rfl
  simp only [render,Form,long_iff,body,(Markers.realized Eti.a p).1,suffix]
  exact eq_comm

/-! ## Complete traces -/

abbrev Trace := Pada × Sign

def run (x : Input) : List (Trace × String) :=
  if admit x then
    (series x).flatMap fun p => (signs x p).map fun s => ((p,s),render x p s)
  else []

def Derives (x : Input) (t : Trace) (w : String) :=
  Tense.Present x.time ∧ (x.party.id = x.actor ∨ ObjectAt x x.party.id) ∧
    Agreement.CertifiedChoice x.party x.associate t.1 (Agreement.make t.1 .prathama .eka) ∧
    Permitted x t.1 ∧ Suitable (focus x) t.2 ∧ Form x t.1 t.2 w

theorem analysis (x : Input) (t : Trace) (w : String) :
    Derives x t w ↔ Domain x ∧ Permitted x t.1 ∧ Suitable (focus x) t.2 ∧ Form x t.1 t.2 w := by
  have c : Agreement.CertifiedChoice x.party x.associate t.1
      (Agreement.make t.1 .prathama .eka) ↔
      Personal.controller x.party x.associate = some Eti.a := by
    rw [Agreement.controls]
    exact and_iff_left rfl
  rw [Derives,c]
  simp only [Domain,and_assoc]

-- connects: Panini.Certified.Voices | Panini.Certified.RootGrades | exact | The preverb, event reading and expressed role determine every legal kram sign, root length and finite ending in this domain.
theorem exact (x : Input) (t : Trace) (w : String) :
    (t,w) ∈ run x ↔ Derives x t w := by
  obtain ⟨p,s⟩ := t
  rw [run,analysis]
  split
  · rename_i h
    rw [and_iff_right ((admit_iff x).mp h),List.mem_flatMap]
    constructor
    · rintro ⟨v,hv,h⟩
      obtain ⟨u,hu,e⟩ := List.mem_map.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Prod.mk.inj e).1
      exact ⟨(series_iff ..).mp hv,(signs_iff ..).mp hu,(render_iff ..).mp (Prod.mk.inj e).2⟩
    · rintro ⟨a,b,c⟩
      exact ⟨p,(series_iff ..).mpr a,List.mem_map.mpr
        ⟨s,(signs_iff ..).mpr b,Prod.ext rfl ((render_iff ..).mpr c)⟩⟩
  · rename_i n
    simp [mt (admit_iff x).mpr n]

theorem progress (x : Input) : Domain x ↔ ∃ t w, Derives x t w := by
  constructor
  · intro h
    have hp : ∃ p, Permitted x p := by
      cases f : focus x with
      | patient => exact ⟨.atmane,by simp [Permitted,f]⟩
      | agent =>
        by_cases a : Required x
        · exact ⟨.atmane,by simp [Permitted,f,a]⟩
        · exact ⟨.parasmai,by simp [Permitted,f,a]⟩
    obtain ⟨p,v⟩ := hp
    have hs : ∃ s, Suitable (focus x) s := by
      cases focus x
      · exact ⟨.sap,.inl ⟨rfl,.inr rfl⟩⟩
      · exact ⟨.yak,.inr ⟨rfl,rfl⟩⟩
    obtain ⟨s,b⟩ := hs
    exact ⟨(p,s),render x p s,(analysis ..).mpr ⟨h,v,b,(render_iff ..).mp rfl⟩⟩
  · rintro ⟨t,w,k⟩
    exact ((analysis ..).mp k).1

def grammar : Pass Input Trace String where
  accepts := Domain
  allows := Derives
  run := run
  checked := exact
  progress := progress

/-- Only finite scans over sense reports, dependents, times and fixed
marker sequences occur. At most two series, each with at most two signs.
Both independent choices must be open to attain the bound. -/
theorem bound (x : Input) : (run x).length ≤ 4 := by
  have slots (p : Pada) : signs x p =
      if focus x = .agent then [Sign.syan,.sap] else [.yak] := by
    cases f : focus x <;>
      simp [signs,List.filter_cons,license_iff,f,Suitable]
  simp only [run,series,patient_middle,slots]
  cases admit x <;> cases focus x <;> cases RemainingVoices.defaultRun (residual x) <;>
    cases Voices.permit (probe x) <;> simp

def sample (u : Preverb) (s : Voices.Meaning) : Input :=
  {time := {now := 2,dawn := 0,recent := 0,first := ⟨1,none⟩},
   actor := 7, party := ⟨7,1⟩, event := 5, pre := u, senses := [(5,s)]}

theorem stride :
    grammar.outputs (sample .vi .stride) = ["vikramyate","vikramate"] ∧
    grammar.outputs (sample .vi .other) = ["vikrāmyati","vikrāmati"] ∧
    grammar.outputs {sample .vi .stride with senses := [(4,.stride)]} =
      ["vikrāmyati","vikrāmati"] := by
  exact ⟨rfl,rfl,rfl⟩

theorem two_options :
    grammar.outputs (sample .bare .other) = ["krāmyati","krāmati","kramyate","kramate"] ∧
    grammar.outputs (sample .bare .expansion) = ["kramyate","kramate"] ∧
    grammar.outputs (sample .para .expansion) = ["parākramyate","parākramate"] ∧
    grammar.outputs (sample .vi .expansion) = ["vikrāmyati","vikrāmati"] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem environment :
    grammar.outputs {sample .aa .rise with luminaries := [7]} = ["ākramyate","ākramate"] ∧
    grammar.outputs {sample .aa .rise with luminaries := [8]} = ["ākrāmyati","ākrāmati"] ∧
    grammar.outputs (sample .pra .begin) = ["prakramyate","prakramate"] ∧
    grammar.outputs (sample .pra .other) = ["prakrāmyati","prakrāmati"] :=
  ⟨rfl,rfl,rfl,rfl⟩

def crossing : Input :=
  {sample .ati .other with dependents := [(5,9,.object)]}

theorem change_controller :
    grammar.outputs crossing = ["atikrāmyati","atikrāmati"] ∧
    run {crossing with party := ⟨9,1⟩} = [((.atmane,.yak),"atikramyate")] ∧
    run {crossing with party := ⟨9,1⟩,dependents := [(5,9,.means)]} = [] ∧
    run {crossing with party := ⟨9,1⟩,dependents := [(4,9,.object),(5,8,.object)]} = [] ∧
    run {crossing with party := ⟨7,2⟩} = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- The same audible -ya- and ending can have two distinct histories.
Changing the participant exchanges śyan for yak, even when the surface
does not distinguish them. -/
theorem homophonous :
    let x := {crossing with pre := Preverb.bare}
    let y := {x with party := ⟨9,1⟩}
    ((Pada.atmane,Sign.syan),"kramyate") ∈ run x ∧
    ((Pada.atmane,Sign.yak),"kramyate") ∉ run x ∧
    ((Pada.atmane,Sign.yak),"kramyate") ∈ run y ∧
    ((Pada.atmane,Sign.syan),"kramyate") ∉ run y := by decide

end Panini.Whole.StrideVoice
