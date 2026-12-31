import Panini.Whole.Pass
import Panini.Whole.Agreement
import Panini.Certified.FutureActions
import Panini.Certified.Mood
import Panini.Certified.RootChanges
import Panini.Certified.EndingChanges

/-!
# Which third-person middle ending survives an objection?

Bare labh 'obtain' (Dhātupāṭha 1.1130), ordinary agent, middle series
already licensed, no first/second person participant. All counts are
tested. We project finite predications wholly beyond today. Inputs give
the time ranges denoted by the verb, recurrent calendar kinds (including
the complete intervening list), any expressed partition, the speech act,
lexically analysed groups and causal links. An existential cue has its
existential sense. A group has one target occurrence. Only the cues in
146 and inert words occur here. No other transfers, hopes, mandatory
participles, competing objection particles of 147–148 or Vedic options.

The calendar vetoes constrain ordinary luṭ. Objection supplies its own
menu instead. Query 145 before interruption, specialize by 146, and
only then ask 139 about the surviving menu of this very occurrence.
Unlike Derivation.NearTime (bhū), FutureSpeech (pac), SpecialVoice
(second person) and the prospective ā-gam case, this tests the fate
of the middle third-person series under *loss* of a liṅ ground.
A plural jha may disappear entirely, or it may survive with a or e.
We return technical endings, preserving the ḍ marker of ḍā, showing
liṅ after ran or internal suṭ and sīyuṭ but before s deletion. For live
jh assume the ordinary short-a final sya stem and carry out 7.1.3.
No stem derivation, past augment, later ending changes, accent or joining.

* https://sanskritdocuments.org/doc_z_misc_major_works/dhatupatha.html
* Kāśikā 3.3.13,15,135–139,145–146 including the whole kim kila
  group and explicit absence of the liṅ ground.
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
* Kāśikā 2.4.85 on both triplets, 3.4.78–79,102,105,107 on the
  ordinary and liṅ endings, 7.1.3–5 on a surviving jh after short a.
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
-/
namespace Panini.Whole.NearTime
open Batch Grammar Certified
open FutureActions (Clock LaterDay)
open B018 (Vacana)

inductive Reading where
  | report | disbelief | intolerance
  deriving DecidableEq

inductive Form where
  | simple | periphrastic | potential | conditional
  deriving DecidableEq

structure Input where
  time : Clock
  count : Nat
  event : Nat
  performance : FutureActions.Performance := .single
  dateKind : Option Nat := none
  intervening : List Nat := []
  limit : FutureActions.Bound := .unexpressed
  axis : FutureActions.Division := .other
  part : FutureActions.Side := .undivided
  reading : Reading := .report
  groups : List (Nat × List Mood.Word) := []
  prevented : List (Nat × Nat) := []

def Domain (x : Input) := LaterDay x.time ∧ 0 < x.count

def Bounded (x : Input) := x.limit = .exclusive ∨ x.limit = .inclusive

def Veto (x : Input) :=
  x.performance = .continuous ∨
  (∃ k, x.dateKind = some k ∧ k ∉ x.intervening) ∨
  (Bounded x ∧ x.part = .nearer ∧
    (x.axis = .spatial ∨ x.axis = .temporal .other .other))

def Optional (x : Input) :=
  Bounded x ∧ x.part = .farther ∧ x.axis = .temporal .other .other

def Exclusive (x : Input) :=
  (x.event,[.kim,.kila]) ∈ x.groups ∨ (x.event,[.asti]) ∈ x.groups ∨
  (x.event,[.bhavati]) ∈ x.groups ∨ (x.event,[.vidyate]) ∈ x.groups

def Failed (x : Input) := ∃ cause, (cause,x.event) ∈ x.prevented

/-- Independent permissions. A farther partition can add the simple
future, but cannot restore a periphrastic future barred by continuity. -/
def Licensed (x : Input) (k : Form) :=
  (x.reading = .report ∧
    ((k = .simple ∧ (Veto x ∨ Optional x)) ∨ (k = .periphrastic ∧ ¬Veto x))) ∨
  (x.reading ≠ .report ∧
    ((k = .simple ∧ Exclusive x) ∨
      (¬Exclusive x ∧ ((k = .conditional ∧ Failed x) ∨
        ((k = .simple ∨ k = .potential) ∧ ¬Failed x)))))

def host (x : Input) : FutureActions.Host := ⟨"labh",x.event⟩

def testAt {α : Type} (x : Input) (rule : FutureActions.Host → α → List FutureActions.Act)
    (info : α) (op : FutureActions.Act) :=
  FutureActions.check rule ⟨host x,info,host x,op⟩

def remote (x : Input) := testAt x FutureActions.subsequentDay x.time (.grant "luṭ")

theorem remote_iff (x : Input) : remote x = true ↔ LaterDay x.time := by
  rw [remote,testAt,FutureActions.exactSubsequentDay.iff_spec]
  simp [FutureActions.SubsequentDay,FutureActions.fixed]

def division (x : Input) : FutureActions.Partition := ⟨x.time,x.limit,x.part,x.axis⟩

def bar (x : Input) :=
  testAt x FutureActions.continuity ⟨x.time,x.performance,x.dateKind,x.intervening⟩
      (.veto "luṭ") ||
  testAt x FutureActions.route (division x) (.veto "luṭ") ||
  testAt x FutureActions.nearer (division x) (.veto "luṭ")

def varies (x : Input) := testAt x FutureActions.farther (division x) (.veto "luṭ")

def calendar (x : Input) : List Form :=
  let restoration := if testAt x FutureActions.generalFuture x.time (.grant "lṛṭ")
    then [Form.simple] else []
  if bar x then restoration
  else if varies x then restoration ++ [.periphrastic]
  else [.periphrastic]

theorem bar_iff (x : Input) (h : LaterDay x.time) : bar x = true ↔ Veto x := by
  simp only [bar,testAt,Bool.or_eq_true,FutureActions.exactContinuity.iff_spec,
    FutureActions.exactRoute.iff_spec,FutureActions.exactNearer.iff_spec]
  simp [FutureActions.Continuity,FutureActions.Route,FutureActions.Nearer,
    FutureActions.TimeDivision,FutureActions.Bounded,FutureActions.fixed,
    division,Veto,h,or_assoc,Bounded]
  rw [and_or_left,and_or_left]
  simp [and_assoc,and_left_comm,and_comm]

theorem varies_iff (x : Input) (h : LaterDay x.time) : varies x = true ↔ Optional x := by
  rw [varies,testAt,FutureActions.exactFarther.iff_spec]
  simp [FutureActions.Farther,FutureActions.TimeDivision,FutureActions.Bounded,
    FutureActions.fixed,division,Optional,Bounded,h,and_assoc,and_left_comm,and_comm]

theorem calendar_iff (x : Input) (h : LaterDay x.time) (k : Form) :
    k ∈ calendar x ↔ (k = .simple ∧ (Veto x ∨ Optional x)) ∨
      (k = .periphrastic ∧ ¬Veto x) := by
  have g : testAt x FutureActions.generalFuture x.time (.grant "lṛṭ") = true :=
    (FutureActions.exactGeneralFuture.iff_spec _).mpr ⟨rfl,h.1,rfl⟩
  rw [← bar_iff x h,← varies_iff x h]
  cases b : bar x <;> cases v : varies x <;> simp [calendar,g,b,v]

/-- Keep the analysed units of a single event intact, including the
distinction between a two-word unit and two one-word units. -/
def units (x : Input) := (x.groups.filter (fun g => g.1 == x.event)).map Prod.snd

theorem units_iff (x : Input) (u : List Mood.Word) :
    u ∈ units x ↔ (x.event,u) ∈ x.groups := by
  simp [units,List.mem_map]

def query (x : Input) (a : Mood.Affix) : Mood.Query :=
  {proposed := a, event := x.event, time := .future, units := units x,
   sense := match x.reading with
     | .report => .other | .disbelief => .disbelief | .intolerance => .intolerance}

def special (x : Input) :=
  Mood.run .direct Mood.exclusiveFuture (Mood.single (.tense .lrt))
    (query x (.tense .lrt))

def ordinary (x : Input) (a : Mood.Affix) :=
  Mood.run .early Mood.objecting (Mood.two .ling (.tense .lrt)) (query x a)

theorem special_iff (x : Input) :
    special x = true ↔ x.reading ≠ .report ∧ Exclusive x := by
  rw [special,Mood.exactExclusiveFuture.iff_spec]
  cases e : x.reading <;>
    simp [Mood.ExclusiveFuture,Mood.Verb,Mood.Objection,query,e,units_iff,Exclusive]

theorem ordinary_iff (x : Input) (a : Mood.Affix) :
    ordinary x a = true ↔ x.reading ≠ .report ∧ (a = .ling ∨ a = .tense .lrt) := by
  rw [ordinary,Mood.exactObjection.iff_spec]
  cases e : x.reading <;>
    simp [Mood.ObjectionChoices,Mood.Verb,Mood.Objection,Mood.Early,
      Mood.Interrupted,query,e]

/-- Before nonrealization, the specific objection has priority.
The rule numbers label the computed source and never enter the input. -/
def menu (x : Input) : List Form :=
  if special x then [.simple]
  else (if ordinary x .ling then [.potential] else []) ++
       (if ordinary x (.tense .lrt) then [.simple] else [])

def label : Form → String
  | .simple => "lṛṭ" | .periphrastic => "luṭ"
  | .potential => "liṅ" | .conditional => "lṛṅ"

def ground (x : Input) : FutureActions.Ground :=
  ⟨if special x then 146 else 145,
   (menu x).map fun k => ⟨host x,.grant (label k)⟩⟩

def interrupt (x : Input) :=
  testAt x FutureActions.nonrealFuture ⟨x.time,ground x,x.prevented⟩ (.grant "lṛṅ")

theorem menu_eq (x : Input) :
    menu x = if x.reading = .report then []
      else if special x then [.simple] else [.potential,.simple] := by
  by_cases a : x.reading = .report
  · have b : special x ≠ true := fun h => (special_iff x |>.mp h).1 a
    simp [menu,b,ordinary_iff,a]
  · cases b : special x <;> simp [menu,b,ordinary_iff,a]

-- connects: Panini.Certified.Mood | Panini.Certified.FutureActions | interrupt_iff | Specializing the ordinary objection first removes the liṅ proposal that could otherwise activate future lṛṅ.
theorem interrupt_iff (x : Input) (h : LaterDay x.time) :
    interrupt x = true ↔ x.reading ≠ .report ∧ ¬Exclusive x ∧ Failed x := by
  rw [interrupt,testAt,FutureActions.exactNonrealFuture.iff_spec]
  have m : FutureActions.Ling (host x) (ground x) ↔
      x.reading ≠ .report ∧ ¬Exclusive x := by
    by_cases r : x.reading = .report
    · simp [FutureActions.Ling,ground,menu_eq,r]
    · have e : special x = true ↔ Exclusive x := (special_iff x).trans (and_iff_right r)
      rw [← e]
      cases s : special x <;> simp [FutureActions.Ling,ground,menu_eq,r,s,label]
  simp only [FutureActions.NonrealFuture,FutureActions.fixed,FutureActions.Blocked,
    m,h.1,true_and,and_true,Failed,and_assoc]
  rfl

def choose (x : Input) : List Form :=
  if remote x then
    if (menu x).isEmpty then calendar x
    else if interrupt x then [.conditional] else menu x
  else []

-- connects: Panini.Certified.FutureActions | Panini.Certified.Mood | choose_iff | A later-day forecast passes through ordinary vetoes or the specialized modal prescription before yielding finite choices.
theorem choose_iff (x : Input) (k : Form) :
    k ∈ choose x ↔ LaterDay x.time ∧ Licensed x k := by
  by_cases h : LaterDay x.time
  · rw [choose,if_pos ((remote_iff x).mpr h),and_iff_right h,menu_eq]
    by_cases r : x.reading = .report
    · simp [r,Licensed,calendar_iff x h]
    · have e : special x = true ↔ Exclusive x := (special_iff x).trans (and_iff_right r)
      by_cases a : Exclusive x
      · simp [r,e,a,interrupt_iff x h,Licensed]
      · by_cases b : Failed x <;>
          simp [r,e,a,b,interrupt_iff x h,Licensed,or_comm]
  · simp [choose,remote_iff,h]

theorem choice_bound (x : Input) : (choose x).length ≤ 2 := by
  unfold choose
  rw [menu_eq]
  by_cases r : x.reading = .report
  · unfold calendar
    cases remote x <;> cases bar x <;> cases varies x <;>
      cases testAt x FutureActions.generalFuture x.time (.grant "lṛṭ") <;> simp [r]
  · cases s : special x <;> cases remote x <;> cases interrupt x <;> simp [r]

theorem available (x : Input) : ∃ k, Licensed x k := by
  by_cases r : x.reading = .report
  · by_cases b : Veto x
    · exact ⟨.simple,.inl ⟨r,.inl ⟨rfl,.inl b⟩⟩⟩
    · exact ⟨.periphrastic,.inl ⟨r,.inr ⟨rfl,b⟩⟩⟩
  · by_cases e : Exclusive x
    · exact ⟨.simple,.inr ⟨r,.inl ⟨rfl,e⟩⟩⟩
    · by_cases f : Failed x
      · exact ⟨.conditional,.inr ⟨r,.inr ⟨e,.inl ⟨rfl,f⟩⟩⟩⟩
      · exact ⟨.potential,.inr ⟨r,.inr ⟨e,.inr ⟨.inr rfl,f⟩⟩⟩⟩

structure Slot where
  form : Form
  number : Vacana
  deriving DecidableEq

def numbered (x : Input) (n : Vacana) (s : Slot) :=
  Personal.CountFits x.count n ∧ s.number = n ∧ LaterDay x.time ∧ Licensed x s.form

def slots (x : Input) :=
  (Personal.number x.count).toList.flatMap fun n =>
    (choose x).map fun k => (n,Slot.mk k n)

theorem number_iff (m : Nat) (n : Vacana) :
    Personal.number m = some n ↔ Personal.CountFits m n := by
  have h := Personal.controller_iff ⟨0,m⟩ none .prathama n
  simpa [Personal.controller,B018.agree] using h

theorem slots_iff (x : Input) (n : Vacana) (s : Slot) :
    (n,s) ∈ slots x ↔ numbered x n s := by
  rcases s with ⟨k,u⟩
  simp [slots,List.mem_flatMap,List.mem_map,number_iff,choose_iff,
    numbered,and_assoc,and_left_comm,and_comm,eq_comm (a := u)]

def select : Pass Input Vacana Slot where
  accepts := Domain
  allows := numbered
  run := slots
  checked := slots_iff
  progress := by
    intro x
    constructor
    · rintro ⟨h,hc⟩
      obtain ⟨k,hk⟩ := available x
      have num : ∃ n, Personal.CountFits x.count n := by
        by_cases a : x.count = 1
        · exact ⟨.eka,a⟩
        by_cases b : x.count = 2
        · exact ⟨.dvi,b⟩
        exact ⟨.bahu,show 3 ≤ x.count by omega⟩
      obtain ⟨n,hn⟩ := num
      exact ⟨n,⟨k,n⟩,hn,rfl,h,hk⟩
    · rintro ⟨n,_,hn,_,h,_⟩
      exact ⟨h,by cases n <;> simp only [Personal.CountFits] at hn <;> omega⟩

def citation (n : Vacana) := (Agreement.make .atmane .prathama n).citation

def cell (s : Slot) : AgreementEndings.Cell :=
  ⟨match s.form with
    | .simple => .lrt | .periphrastic => .lut
    | .potential => .ling | .conditional => .lrng,
   .atma,.prathama,Personal.number62 s.number⟩

def replacement : Vacana → RootChanges.Replacement
  | .eka => .daMarked | .dvi => .rau | .bahu => .ras

def trial (s : Slot) : RootChanges.Future :=
  ⟨match s.form with
    | .simple => .lrt | .periphrastic => .lut
    | .potential => .ling | .conditional => .lrng,
   ⟨.atmane,.prathama,match s.number with
    | .eka => .sg | .dvi => .du | .bahu => .pl⟩,
   replacement s.number⟩

def replaced : RootChanges.Replacement → String
  | .daMarked => "ḍā" | .rau => "rau" | .ras => "ras"
  | .unchanged | .other => ""

def tit (s : Slot) := (AgreementEndings.middle (cell s)).2

def body (s : Slot) :=
  B062.sut (B062.lingBase .atma .prathama (Personal.number62 s.number))

def internal (s : Slot) :=
  AgreementEndings.innerRun .ran ⟨cell s,body s⟩ ||
  AgreementEndings.innerRun .insertS ⟨cell s,body s⟩

def potential (s : Slot) :=
  (AgreementEndings.initial none ⟨cell s,body s⟩).map fun a => AgreementEndings.spell a.1

def edits (s : Slot) : List String :=
  if AgreementEndings.test AgreementEndings.assign ⟨cell s,citation s.number⟩ then
    if RootChanges.futureEdit (trial s) then [replaced (trial s).proposed]
    else if AgreementEndings.middleRun .ti ⟨cell s,tit s⟩ then [tit s]
    else if internal s then potential s else [citation s.number]
  else []

theorem allotted (s : Slot) :
    AgreementEndings.test AgreementEndings.assign ⟨cell s,citation s.number⟩ = true := by
  rw [AgreementEndings.exactTing.iff_spec,AgreementEndings.assignment,
    AgreementEndings.indexed]
  rcases s with ⟨k,n⟩
  cases k <;> cases n <;> exact ⟨by decide,rfl⟩

theorem whole_iff (s : Slot) :
    RootChanges.futureEdit (trial s) = true ↔ s.form = .periphrastic := by
  rw [RootChanges.exactLut.iff_spec]
  rcases s with ⟨k,n⟩
  cases k <;> cases n <;> simp [RootChanges.futureSpec,trial,replacement]

theorem middle_iff (s : Slot) :
    AgreementEndings.middleRun .ti ⟨cell s,tit s⟩ = true ↔
      s.form = .simple ∨ s.form = .periphrastic := by
  rw [AgreementEndings.exactTi.iff_spec]
  rcases s with ⟨k,n⟩
  cases k <;> cases n <;> simp [AgreementEndings.middleSpec,AgreementEndings.Tit,cell] <;> rfl

theorem internal_iff (s : Slot) :
    internal s = true ↔ s.form = .potential := by
  rw [internal,Bool.or_eq_true,AgreementEndings.exactRan.iff_spec,
    AgreementEndings.exactSut.iff_spec]
  rcases s with ⟨k,n⟩
  cases k <;> cases n <;> simp [AgreementEndings.innerSpec,AgreementEndings.inside,cell,Personal.number62] <;> rfl

theorem augmented_iff (s : Slot) (w : String) :
    w ∈ potential s ↔ s.form = .potential ∧
      w = AgreementEndings.spell ([.s,.ii,.y] ++ body s) := by
  have h (a : AgreementEndings.Augmented) :
      a ∈ AgreementEndings.initial none ⟨cell s,body s⟩ ↔
      s.form = .potential ∧ a = ([.s,.ii,.y] ++ body s,false,none) := by
    rw [← AgreementEndings.test_iff (AgreementEndings.initial none) ⟨⟨cell s,body s⟩,a⟩,
      AgreementEndings.exactSiyut.iff_spec]
    rcases s with ⟨k,n⟩
    cases k <;> simp [AgreementEndings.augSpec,cell]
  simp only [potential,List.mem_map,h]
  constructor
  · rintro ⟨a,⟨k,rfl⟩,rfl⟩
    exact ⟨k,rfl⟩
  · rintro ⟨k,rfl⟩
    exact ⟨_,⟨k,rfl⟩,rfl⟩

def prior : Form → Vacana → String
  | .simple,.eka => "te" | .simple,.dvi => "āte" | .simple,.bahu => "jhe"
  | .periphrastic,.eka => "ḍā" | .periphrastic,.dvi => "rau"
  | .periphrastic,.bahu => "ras"
  | .conditional,.eka => "ta" | .conditional,.dvi => "ātām" | .conditional,.bahu => "jha"
  | .potential,.eka => "sīysta" | .potential,.dvi => "sīyāstām" | .potential,.bahu => "sīyran"

-- connects: Panini.Certified.RootChanges | Panini.Certified.AgreementEndings | edits_iff | Whole-ending replacement wins in luṭ even when 3.4.79 offers its competing e. Liṅ takes ran or suṭ before the initial augment.
theorem edits_iff (s : Slot) (w : String) : w ∈ edits s ↔ w = prior s.form s.number := by
  simp only [edits,allotted,if_true,whole_iff,middle_iff,internal_iff]
  rcases s with ⟨k,n⟩
  cases k <;> cases n <;> simp only [reduceCtorEq,or_false,or_true,if_false,if_true,
    List.mem_singleton,augmented_iff,true_and] <;> rfl

/-- The input to 7.1.3 is the *output* of the earlier choices. Only
the surviving jh of a sya stem can reach this test. The SLP1 host
records the short final vowel of the ordinary thematic environment. -/
def expand (w : String) : Option String :=
  match w.toList with
  | ['j','h',v] =>
    let q : EndingChanges.Jh :=
      {domain := .middle, host := "lapsya".toList, after := [v], output := ['a','n','t',v]}
    if EndingChanges.defaultRun q then some (String.mk q.output) else none
  | _ => some w

def target : Form → Vacana → String
  | .simple,.eka => "te" | .simple,.dvi => "āte" | .simple,.bahu => "ante"
  | .periphrastic,.eka => "ḍā" | .periphrastic,.dvi => "rau"
  | .periphrastic,.bahu => "ras"
  | .conditional,.eka => "ta" | .conditional,.dvi => "ātām" | .conditional,.bahu => "anta"
  | .potential,.eka => "sīysta" | .potential,.dvi => "sīyāstām" | .potential,.bahu => "sīyran"

theorem expansion (k : Form) (n : Vacana) :
    expand (prior k n) = some (target k n) := by
  have a (v : Char) :
      EndingChanges.defaultRun {domain := .middle, host := "lapsya".toList, after := [v], output := ['a','n','t',v]} = true := by
    rw [EndingChanges.exactAnt.iff_spec]
    refine ⟨⟨rfl,.inr (.inl rfl)⟩,?_,?_,rfl⟩
    · simp [EndingChanges.Doubled]
    · rintro ⟨_,_,p,c,h,hc⟩
      have u := congrArg List.getLast? h
      simp at u
      exact hc u.symm
  have h (v : Char) :
      expand (String.mk ['j','h',v]) = some (String.mk ['a','n','t',v]) := by
    change (if EndingChanges.defaultRun {domain := .middle, host := "lapsya".toList, after := [v], output := ['a','n','t',v]}
      then some (String.mk ['a','n','t',v]) else none) = _
    rw [if_pos (a v)]
  cases k <;> cases n <;> first | exact h 'a' | exact h 'e' | rfl

def effects (s : Slot) := (edits s).filterMap fun w => (expand w).map (w,·)

-- connects: Panini.Certified.AgreementEndings | Panini.Certified.EndingChanges | effects_iff | Only jhe and jha retain a live jh. The two whole replacements have removed its target.
theorem effects_iff (s : Slot) (w y : String) :
    (w,y) ∈ effects s ↔ w = prior s.form s.number ∧ y = target s.form s.number := by
  simp only [effects,List.mem_filterMap,edits_iff,exists_eq_left,expansion,Option.map_some,
    Option.some.injEq,Prod.mk.injEq]
  change some (prior s.form s.number,target s.form s.number) = some (w,y) ↔ _
  rw [Option.some.injEq,Prod.mk.injEq]
  exact and_congr eq_comm eq_comm

def finish : Pass Slot String String where
  accepts _ := True
  allows s w y := w = prior s.form s.number ∧ y = target s.form s.number
  run := effects
  checked := effects_iff
  progress := by intro s; exact iff_of_true trivial ⟨_,_,rfl,rfl⟩

theorem feeds : select.Feeds finish := by intro _ _ _ _; trivial

def derive := select.chain finish feeds

theorem trace_iff (x : Input) (n : Vacana) (s : Slot) (w y : String) :
    ((n,s,w),y) ∈ derive.run x ↔
      numbered x n s ∧ w = prior s.form s.number ∧ y = target s.form s.number :=
  derive.checked x (n,s,w) y

def Result (x : Input) (y : String) :=
  LaterDay x.time ∧ ∃ k n, Licensed x k ∧ Personal.CountFits x.count n ∧ y = target k n

-- connects: Panini.Certified.Mood | Panini.Certified.RootChanges | sound_complete | The exclusive future, surviving ordinary future and nonrealization control which substitute survives in the selected middle cell.
theorem sound_complete (x : Input) (y : String) : y ∈ derive.outputs x ↔ Result x y := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨n,⟨k,u⟩,w⟩,⟨hn,he,h,hk⟩,_,hy⟩
    change u = n at he
    subst u
    exact ⟨h,k,n,hk,hn,hy⟩
  · rintro ⟨h,k,n,hk,hn,rfl⟩
    exact ⟨(n,⟨k,n⟩,prior k n),⟨hn,rfl,h,hk⟩,rfl,rfl⟩

theorem progress (x : Input) : Domain x ↔ derive.outputs x ≠ [] := by
  change derive.accepts x ↔ _
  rw [Pass.productive]
  simp [Pass.outputs]

theorem continues (x : Input) (n : Vacana) (s : Slot) (h : (n,s) ∈ slots x) :
    ∃ w y, ((n,s,w),y) ∈ derive.run x := select.continues finish feeds h

theorem distinguish (k j : Form) (n m : Vacana) :
    target k n = target j m ↔ k = j ∧ n = m := by
  cases k <;> cases j <;> cases n <;> cases m <;> decide

theorem read_back (x : Input) (k : Form) (n : Vacana) :
    target k n ∈ derive.outputs x ↔
      LaterDay x.time ∧ Licensed x k ∧ Personal.CountFits x.count n := by
  simp [sound_complete,Result,distinguish]

/-- A farther division cannot reinstate the periphrastic alternative
if, for example, the period is the next of its kind. -/
theorem both_futures (x : Input) (n : Vacana) :
    target .simple n ∈ derive.outputs x ∧ target .periphrastic n ∈ derive.outputs x ↔
      LaterDay x.time ∧ Personal.CountFits x.count n ∧ x.reading = .report ∧
        Optional x ∧ ¬Veto x := by
  rw [read_back,read_back]
  constructor
  · rintro ⟨⟨_,hs,_⟩,h,hp,hc⟩
    have p : x.reading = .report ∧ ¬Veto x := by simpa [Licensed] using hp
    have opt : Veto x ∨ Optional x := by simpa [Licensed,p.1] using hs
    exact ⟨h,hc,p.1,opt.resolve_left p.2,p.2⟩
  · rintro ⟨h,hc,r,t,b⟩
    exact ⟨⟨h,.inl ⟨r,.inl ⟨rfl,.inr t⟩⟩,hc⟩,h,.inl ⟨r,.inr ⟨rfl,b⟩⟩,hc⟩

theorem conditional_iff (x : Input) (n : Vacana) :
    target .conditional n ∈ derive.outputs x ↔ LaterDay x.time ∧
      x.reading ≠ .report ∧ ¬Exclusive x ∧ Failed x ∧ Personal.CountFits x.count n := by
  simp [read_back,Licensed,and_assoc]

/-- Two finite passes. The second has exactly one continuation on
every intermediate. Filtering links and time spans uses list recursion. -/
theorem bound (x : Input) : (derive.outputs x).length ≤ 2 := by
  have e (s : Slot) : finish.outputs s = [target s.form s.number] := by
    rcases s with ⟨k,n⟩
    cases k <;> cases n <;> rfl
  rw [derive,Pass.outputs_chain]
  change (((slots x).map Prod.snd).flatMap finish.outputs).length ≤ 2
  rw [slots]
  cases Personal.number x.count with
  | none => simp
  | some n =>
    have g : finish.outputs = fun s => [target s.form s.number] := funext e
    rw [g]
    have ones (l : List Form) : (l.map (fun _ => (1 : Nat))).sum = l.length := by
      induction l with
      | nil => rfl
      | cons k l ih => simp [ih,Nat.add_comm]
    simpa [List.flatMap_map,Function.comp_def,ones] using choice_bound x

private def forecast : Input :=
  {time := ⟨10,2,20,⟨25,some 0⟩,[],1⟩, count := 4, event := 7,
   axis := .temporal .other .other, part := .farther, limit := .inclusive}

private def disbelief : Input :=
  {forecast with reading := .disbelief, groups := [(7,[.kim]),(7,[.kila]),(8,[.asti])], prevented := [(5,7)]}

theorem contrasts :
    derive.outputs forecast = ["ante","ras"] ∧
    derive.outputs {forecast with dateKind := some 5, intervening := [2,4]} = ["ante"] ∧
    derive.outputs {forecast with dateKind := some 5, intervening := [2,5]} = ["ante","ras"] ∧
    derive.outputs {forecast with part := .nearer, count := 2} = ["āte"] ∧
    derive.outputs {forecast with part := .nearer, count := 2, axis := .temporal .other .night} = ["rau"] := by decide

theorem objection :
    derive.outputs disbelief = ["anta"] ∧
    derive.outputs {disbelief with prevented := [(5,8)]} = ["sīyran","ante"] ∧
    derive.outputs {disbelief with groups := [(7,[.kim,.kila])]} = ["ante"] ∧
    derive.outputs {disbelief with groups := [(7,[.asti])], count := 1} = ["te"] ∧
    derive.outputs {disbelief with reading := .intolerance, count := 2, prevented := []}
      = ["sīyāstām","āte"] := by decide

theorem rejected :
    derive.outputs {forecast with count := 0} = [] ∧
    derive.outputs {forecast with time := {forecast.time with more := [⟨11,some 0⟩]}} = [] ∧
    "ras" ∉ derive.outputs disbelief ∧
    "anta" ∉ derive.outputs {disbelief with groups := [(7,[.vidyate])]} := by decide

end Panini.Whole.NearTime
