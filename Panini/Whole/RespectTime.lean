import Panini.Whole.Agreement
import Panini.Whole.Pass
import Panini.Certified.FutureActions
import Panini.Certified.Mood
import Panini.Certified.AgreementEndings
import Panini.Certified.EndingChanges

/-!
# When a directive permits the whole replacement of jhi

Finite projection of 3.3.161–166. We compare respectful employment with
dispatch, free permission and due time. In those three senses liṅ needs
a start strictly beyond one muhūrta. In respectful employment it does
not. In both families sma linked to this event removes that alternative.
Other senses here are outside the projection. The ordinary kṛtyas of
163–164 are nonfinite, so the temporal queries project out that inventory.

The input supplies a single nonnegative delay in ticks, the targets of
all instances of sma, a disambiguated force without competing cues, one
ordinary agent controller and an already licensed parasmaipada analysis.
There are no time nominals, prohibitions, blessings or Vedic options.
We check third plural, including reference of one possible associated
pronoun. This differs from the addressed singular hi of Whole.Directive,
the aorist jhi of SignLoss and the present accent problem of EndingTone.
Here the particle changes whether jhi survives at all for 7.1.3–4.

The stem is supplied at the jh interface with its abhyasta status.
SLP1 antu and atu are ending bodies before junction. The third output
is technical jus, prior to marker loss. No stem derivation, liṅ augments,
later phonology, accent or complete words are asserted.

Kāśikā on the two families and the restrictions on 164–165, and
Bālamanoramā on the end of the delay restriction at 166
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.166.htm
Kāśikā on the u change, whole substitution and its priority over both
jh expansions. The examples below use supplied analyses, with no claim
that a particular combination of discourse circumstances is attested.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.86.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.108.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.3.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.4.htm
-/

namespace Panini.Whole.RespectTime
open Batch Certified Grammar
open AgreementEndings (Cell test assign editRun optActions)
open EndingChanges (Status)

inductive Force where
  | respect | dispatch | permission | timely | description
  deriving DecidableEq

structure Stem where
  first : Char
  rest : List Char
  status : Status
  deriving DecidableEq

structure Input where
  event : Nat
  stem : Stem
  actor : Personal.Party
  force : Force
  delay : Nat
  extraTicks : Nat
  smaTargets : List Nat := []
  associate : Option B018.Associate := none

def Direct (x : Input) :=
  x.force = .dispatch ∨ x.force = .permission ∨ x.force = .timely

def Family (x : Input) := x.force = .respect ∨ Direct x

def Additional (x : Input) :=
  (x.force = .respect ∨ (Direct x ∧ x.extraTicks + 1 < x.delay)) ∧
  x.event ∉ x.smaTargets

def Group (x : Input) :=
  B018.agree x.actor.id x.associate = .prathama ∧ 3 ≤ x.actor.count

def Domain (x : Input) := Group x ∧ Family x

def sense : Force → Mood.Sense
  | .respect => .respectfulEmployment
  | .dispatch => .dispatch
  | .permission => .permission
  | .timely => .dueTime
  | .description => .other

def request : Force → FutureActions.Situation
  | .dispatch => .dispatch
  | .permission => .permission
  | .timely => .timely
  | _ => .other

def query (x : Input) (a : Mood.Affix) : Mood.Query :=
  { proposed := a, event := x.event, actor := x.actor.id, sense := sense x.force
    units := (x.smaTargets.filter (· == x.event)).map (fun _ => [.sma])
    now := 0, start := x.delay, tickScale := x.extraTicks }

/-- Origin at the speech instant. Neither temporal rule inspects day bounds. -/
def clock (x : Input) : FutureActions.Clock :=
  { now := 0, dawn := 0, lastToday := 0, initial := {first := x.delay}
    extraTicks := x.extraTicks }

def timeQuery (x : Input) (a : String) : FutureActions.Query FutureActions.Request :=
  let h : FutureActions.Host := ⟨String.mk (x.stem.first :: x.stem.rest),x.event⟩
  ⟨h,⟨request x.force,clock x,x.actor.id,[],[]⟩,⟨h,.grant a⟩⟩

theorem linked_iff (x : Input) : Mood.Occurs (query x .lot) .sma ↔ x.event ∈ x.smaTargets := by
  simp [Mood.Occurs,query]
  exact ⟨fun ⟨_,⟨h,_⟩,_⟩ => h,fun h => ⟨[.sma],⟨h,rfl⟩,List.mem_cons_self⟩⟩

theorem beyond_iff (x : Input) :
    Mood.Beyond (query x .lot) ↔ x.extraTicks + 1 < x.delay := by
  simp only [Mood.Beyond,query,Nat.zero_add]
  constructor
  · rintro ⟨n,h⟩
    omega
  · intro h
    exact ⟨x.delay - (x.extraTicks + 1) - 1,by omega⟩

theorem delayed_iff (x : Input) :
    FutureActions.Delayed (clock x) ↔ x.extraTicks + 1 < x.delay := by
  rw [← FutureActions.delayed_iff]
  simp [FutureActions.delayed, FutureActions.after, FutureActions.times, clock]

private theorem directive_iff (x : Input) (a : Mood.Affix) :
    Mood.Directive (query x a) ↔ x.force = .respect := by
  cases h : x.force <;> simp [Mood.Directive,query,h,sense]

private theorem directs_iff (x : Input) (a : String) :
    FutureActions.Directs (timeQuery x a).info ↔ Direct x := by
  cases h : x.force <;> simp [FutureActions.Directs,timeQuery,Direct,h,request]

def command (x : Input) :=
  Mood.run .direct Mood.directives (Mood.single .lot) (query x .lot) ||
  FutureActions.check FutureActions.imperative (timeQuery x "loṭ")

def possible (x : Input) :=
  Mood.run .direct Mood.directives (Mood.single .ling) (query x .ling) ||
  FutureActions.check FutureActions.postponed (timeQuery x "liṅ")

def exclusive (x : Input) :=
  Mood.run .direct Mood.respectfulSma (Mood.single .lot) (query x .lot) ||
  Mood.run .direct Mood.delayedSma (Mood.single .lot) (query x .lot)

theorem command_iff (x : Input) : command x = true ↔ Family x := by
  rw [command,Bool.or_eq_true,Mood.exactDirectiveLot.iff_spec,
    FutureActions.exactImperative.iff_spec,Mood.DirectiveLot,FutureActions.Imperative,
    directive_iff,directs_iff]
  simp [Family,Mood.Verb,query,FutureActions.fixed,timeQuery]

theorem possible_iff (x : Input) : possible x = true ↔
    x.force = .respect ∨ (Direct x ∧ x.extraTicks + 1 < x.delay) := by
  rw [possible,Bool.or_eq_true,Mood.exactDirectiveLing.iff_spec,
    FutureActions.exactPostponed.iff_spec,Mood.DirectiveLing,FutureActions.Postponed,
    directive_iff,directs_iff]
  simp [Mood.Verb,query,FutureActions.fixed,timeQuery,delayed_iff,and_comm]

theorem exclusive_iff (x : Input) : exclusive x = true ↔
    (x.force = .respect ∨ (Direct x ∧ x.extraTicks + 1 < x.delay)) ∧
    x.event ∈ x.smaTargets := by
  have hr : (query x .lot).sense = .respectfulEmployment ↔ x.force = .respect := by
    cases h : x.force <;> simp [query,h,sense]
  have hd : Mood.Direction (query x .lot) ↔ Direct x := by
    cases h : x.force <;> simp [Mood.Direction,query,Direct,h,sense]
  rw [exclusive,Bool.or_eq_true,Mood.exactRespectfulSma.iff_spec,
    Mood.exactDelayedSma.iff_spec,Mood.RespectfulSma,Mood.DelayedSma,hr,hd,
    beyond_iff,linked_iff]
  simp [Mood.Verb,query,or_and_right,and_assoc]

def alternate (x : Input) := possible x && !exclusive x

-- connects: Panini.Certified.FutureActions | Panini.Certified.Mood | priority | The extension beyond one muhūrta and the two distinct sma exceptions compete at one finite event.
theorem priority (x : Input) : alternate x = true ↔ Additional x := by
  rw [alternate,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    possible_iff,exclusive_iff]
  exact ⟨fun ⟨a,h⟩ => ⟨a,fun s => h ⟨a,s⟩⟩,fun ⟨a,h⟩ => ⟨a,fun k => h k.2⟩⟩

def jhi := Agreement.make .parasmai .prathama .bahu

def plural (x : Input) :=
  Personal.controller x.actor x.associate == some ⟨jhi.person,jhi.number⟩

theorem plural_iff (x : Input) : plural x = true ↔ Group x := by
  rw [plural,beq_iff_eq,Personal.controller_iff]
  exact and_congr eq_comm Iff.rfl

theorem certified (x : Input) :
    Agreement.CertifiedChoice x.actor x.associate .parasmai jhi ↔ Group x := by
  rw [Agreement.controls,← plural_iff,plural,beq_iff_eq]
  exact and_iff_left rfl

inductive Choice where
  | lot | ling
  deriving DecidableEq

structure Frame where
  choice : Choice
  stem : Stem
  deriving DecidableEq

def issue (x : Input) : List (Choice × Frame) :=
  if plural x && command x then
    (.lot,⟨.lot,x.stem⟩) :: (if alternate x then [(.ling,⟨.ling,x.stem⟩)] else [])
  else []

def Grant (x : Input) (m : Choice) (f : Frame) :=
  Domain x ∧ f = ⟨m,x.stem⟩ ∧ (m = .ling → Additional x)

theorem issue_iff (x : Input) (m : Choice) (f : Frame) :
    (m,f) ∈ issue x ↔ Grant x m f := by
  have a : (plural x && command x) = true ↔ Domain x := by
    rw [Bool.and_eq_true,plural_iff,command_iff,Domain]
  by_cases h : Domain x
  · rw [issue,if_pos (a.mpr h)]
    cases m <;> cases e : alternate x <;> simp [Grant,h,← priority,e]
  · rw [issue,if_neg (mt a.mp h)]
    simp [Grant,h]

-- connects: Panini.Whole.Agreement | Panini.Certified.Mood | selection | The person, count and marked ending must agree for either mood of this same controller.
theorem selection (x : Input) (m : Choice) :
    (∃ f, (m,f) ∈ issue x) ↔
      Agreement.CertifiedChoice x.actor x.associate .parasmai jhi ∧
      Family x ∧ (m = .ling → Additional x) := by
  rw [certified]
  simp [issue_iff,Grant,Domain,and_assoc]

def select : Pass Input Choice Frame where
  accepts := Domain
  allows := Grant
  run := issue
  checked := issue_iff
  progress x := ⟨fun h => ⟨.lot,⟨.lot,x.stem⟩,h,rfl,by simp⟩,fun ⟨_,_,h⟩ => h.1⟩

/-- Original jhi, after ordinary agreement, enters the selected lakāra. -/
def cell (m : Choice) : Cell :=
  ⟨match m with | .lot => .lot | .ling => .ling, .para,
   Personal.person62 jhi.person,Personal.number62 jhi.number⟩

def assigned (m : Choice) := test assign ⟨cell m,jhi.citation⟩

def replaceAll (m : Choice) :=
  test optActions ⟨⟨(cell m).mode,.original B063.jhi⟩,.jus⟩

def toU (m : Choice) := editRun .toU ⟨cell m,[.jh,.u]⟩

theorem assigned_true (m : Choice) : assigned m = true := by
  rw [assigned,AgreementEndings.exactTing.iff_spec]
  cases m <;> exact ⟨by decide,rfl⟩

theorem whole_iff (m : Choice) : replaceAll m = true ↔ m = .ling := by
  rw [replaceAll,AgreementEndings.exactLingJus.iff_spec]
  cases m <;> simp [AgreementEndings.optSpec,cell,B063.jhi]

theorem vowel_iff (m : Choice) : toU m = true ↔ m = .lot := by
  rw [toU,AgreementEndings.exactU.iff_spec]
  cases m <;> simp [AgreementEndings.editSpec,AgreementEndings.scope,cell] <;>
    exact ⟨rfl,by decide,rfl⟩

def site (s : Stem) (out : String) : EndingChanges.Jh :=
  { domain := .active, host := s.first :: s.rest, status := s.status
    after := ['u'], output := out.toList }

def doubled (s : Stem) := EndingChanges.doubleRun (site s "atu")
def ordinary (s : Stem) := EndingChanges.defaultRun (site s "antu")

theorem doubled_iff (s : Stem) : doubled s = true ↔ s.status ≠ .ordinary := by
  rw [doubled,EndingChanges.exactDouble.iff_spec]
  cases h : s.status <;> simp [EndingChanges.DoubleAt,EndingChanges.Live,
    EndingChanges.Doubled,site,h] <;> rfl

theorem ordinary_iff (s : Stem) : ordinary s = true ↔ s.status = .ordinary := by
  rw [ordinary,EndingChanges.exactAnt.iff_spec]
  cases h : s.status <;> simp [EndingChanges.DefaultChange,EndingChanges.Live,
    EndingChanges.Doubled,EndingChanges.Middle,site,h] <;> rfl

inductive Body where
  | jhu | jus
  deriving DecidableEq

inductive Ending where
  | expanded (slp : String) | jus
  deriving DecidableEq

def resolve (f : Frame) : List (Body × Ending) :=
  if assigned f.choice then
    if replaceAll f.choice then [(.jus,.jus)]
    else if toU f.choice then
      if doubled f.stem then [(.jhu,.expanded "atu")]
      else if ordinary f.stem then [(.jhu,.expanded "antu")]
      else []
    else []
  else []

def Expansion (s : Stem) (z : Ending) :=
  (s.status = .ordinary ∧ z = .expanded "antu") ∨
  (s.status ≠ .ordinary ∧ z = .expanded "atu")

def Realizes (f : Frame) (b : Body) (z : Ending) :=
  (f.choice = .ling ∧ b = .jus ∧ z = .jus) ∨
  (f.choice = .lot ∧ b = .jhu ∧ Expansion f.stem z)

def imperativeBody (s : Stem) : Ending :=
  if s.status = .ordinary then .expanded "antu" else .expanded "atu"

-- connects: Panini.Certified.AgreementEndings | Panini.Certified.EndingChanges | resolve_eq | Only jhu after the i to u change exposes a live jh. Whole jus excludes both ant and at.
theorem resolve_eq (f : Frame) :
    resolve f = [match f.choice with
      | .ling => (.jus,.jus)
      | .lot => (.jhu,imperativeBody f.stem)] := by
  cases h : f.choice <;> by_cases e : f.stem.status = .ordinary <;>
    simp [resolve,assigned_true,whole_iff,vowel_iff,doubled_iff,ordinary_iff,
      imperativeBody,h,e]

theorem resolve_iff (f : Frame) (b : Body) (z : Ending) :
    (b,z) ∈ resolve f ↔ Realizes f b z := by
  rw [resolve_eq]
  cases h : f.choice <;> by_cases e : f.stem.status = .ordinary <;>
    simp [Realizes,Expansion,imperativeBody,h,e]

def finish : Pass Frame Body Ending where
  accepts _ := True
  allows := Realizes
  run := resolve
  checked := resolve_iff
  progress f := by
    simp only [← resolve_iff,resolve_eq]
    exact ⟨fun _ => ⟨_,_,List.mem_cons_self⟩,fun _ => trivial⟩

theorem feeds : select.Feeds finish := fun _ _ _ _ => trivial
def derive := select.chain finish feeds

theorem continues {x : Input} {m : Choice} {f : Frame} (h : (m,f) ∈ issue x) :
    ∃ b z, ((m,f,b),z) ∈ derive.run x := select.continues finish feeds h

theorem trace_iff (x : Input) (m : Choice) (f : Frame) (b : Body) (z : Ending) :
    ((m,f,b),z) ∈ derive.run x ↔ Grant x m f ∧ Realizes f b z :=
  derive.checked _ _ _

def Result (x : Input) (z : Ending) :=
  Domain x ∧ (Expansion x.stem z ∨ (Additional x ∧ z = .jus))

-- connects: Panini.Certified.Mood | Panini.Certified.AgreementEndings | outputs_iff | An event-linked restriction on the additional mood removes precisely the whole jhi replacement after third-plural agreement.
theorem outputs_iff (x : Input) (z : Ending) :
    z ∈ derive.outputs x ↔ Result x z := by
  rw [Pass.realizes]
  change (∃ t : Choice × Frame × Body, Grant x t.1 t.2.1 ∧ Realizes t.2.1 t.2.2 z) ↔ _
  constructor
  · rintro ⟨⟨m,f,b⟩,⟨hx,hf,h⟩,r⟩
    change f = ⟨m,x.stem⟩ at hf
    subst f
    rcases r with ⟨hm,_,hz⟩ | ⟨_,_,hz⟩
    · exact ⟨hx,.inr ⟨h hm,hz⟩⟩
    · exact ⟨hx,.inl hz⟩
  · rintro ⟨hx,hz | ⟨ha,hz⟩⟩
    · exact ⟨(.lot,⟨.lot,x.stem⟩,.jhu),⟨hx,rfl,by simp⟩,.inr ⟨rfl,rfl,hz⟩⟩
    · exact ⟨(.ling,⟨.ling,x.stem⟩,.jus),⟨hx,rfl,fun _ => ha⟩,.inl ⟨rfl,rfl,hz⟩⟩

theorem progress (x : Input) :
    Domain x ↔ imperativeBody x.stem ∈ derive.outputs x := by
  rw [outputs_iff]
  constructor
  · intro hx
    refine ⟨hx,.inl ?_⟩
    by_cases e : x.stem.status = .ordinary <;> simp [Expansion,imperativeBody,e]
  · exact fun h => h.1

theorem jus_iff (x : Input) :
    Ending.jus ∈ derive.outputs x ↔ Domain x ∧ Additional x := by
  simp [outputs_iff,Result,Expansion]

/-- Adding a linked sma deletes precisely the jus branch, if present. -/
theorem restrict (x : Input) (z : Ending) :
    z ∈ derive.outputs {x with smaTargets := x.event :: x.smaTargets} ↔
      z ∈ derive.outputs x ∧ z ≠ .jus := by
  cases z <;> simp [outputs_iff,Result,Expansion,Domain,Family,Group,Direct,Additional]

/-- Two acyclic passes. Each of the two possible finite choices has
    exactly one continuation, regardless of the length of the input lists. -/
theorem bound (x : Input) : (derive.run x).length ≤ 2 := by
  simp only [derive,Pass.chain,select,finish,issue,resolve_eq]
  split
  · split <;> simp
  · simp

private def scene : Input :=
  { event := 7, stem := ⟨'p',"aWa".toList,.ordinary⟩, actor := ⟨9,3⟩,
    force := .respect, delay := 3, extraTicks := 2 }

theorem contrast :
    derive.outputs scene = [.expanded "antu",.jus] ∧
    derive.outputs {scene with smaTargets := [6,7]} = [.expanded "antu"] ∧
    derive.outputs {scene with force := .dispatch} = [.expanded "antu"] ∧
    derive.outputs {scene with force := .dispatch,delay := 4,smaTargets := [6]} =
      [.expanded "antu",.jus] ∧
    derive.outputs {scene with force := .dispatch,delay := 4,smaTargets := [7]} =
      [.expanded "antu"] := by decide

theorem controls :
    derive.outputs {scene with stem := ⟨'j',"akz".toList,.lexical⟩} =
      [.expanded "atu",.jus] ∧
    derive.outputs {scene with stem := ⟨'d',"ad".toList,.repeated⟩,smaTargets := [7]} =
      [.expanded "atu"] ∧
    derive.outputs {scene with actor := ⟨9,2⟩} = [] ∧
    derive.outputs {scene with associate := some ⟨.yusmad,9,.understood⟩} = [] ∧
    derive.outputs {scene with force := .description} = [] := by decide

end Panini.Whole.RespectTime
