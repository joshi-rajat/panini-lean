import Panini.Whole.Pass
import Panini.Certified.ActiveChoice
import Panini.Certified.RemainingVoices
import Panini.Certified.PastStems
import Panini.Certified.AgreementEndings
import Panini.Derivation.Markers
import Panini.Certified.Retention
import Panini.Certified.VerbAlternation
import Panini.Certified.StemChanges
import Panini.Certified.FinalConsonants
import Panini.Certified.ConsonantChoice
import Panini.Batch.B165

/-!
# Two third-singular aorists with a middle option

Ordinary, unprefixed lip in smearing and sic in flowing, already normalized
as simple aniṭ roots with svarita it. A genuine third-person singular agent
and ordinary past narration are given. The event ledger reports principal
results, recipients and linked words. Assume the analysis is exhaustive for
this event, with no independent pada triggers, prohibitive, Vedic usage or
lexical overrides. A word cue must agree in event, fruit and recipient.
Agreement, lexical normalization, iṭ entitlement and tense choice are upstream.
The output is the unaccented word before external junction.

This treats the middle option for aṅ, including the **root** sic followed
by the homonymous **affix** sic. The latter alone loses s. No active
sigmatic grade, 2.4 luk, third plural, intensive or desiderative enters.

Kāśikā on principal benefit and separate indication (1.3.72,77,78)
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
On cli, ordinary sic and its pronunciation-only i, and the two padas
(3.1.43–44,53–54), including all six example words below
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.44.htm
Nyāsa on the middle pair connects kit, blocked guṇa, s-loss and kutva
https://ashtadhyayi.com/nyaas/10?scroll=nyaas-31054
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.11.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.26.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.30.htm
-/

namespace Panini.Whole.AoristStem
open Batch Certified Derivation
open PastStems (Pada)
open B186 (Form)

inductive Root where
  | smear | flow
  deriving DecidableEq

def Root.first : Root → Sound
  | .smear => .l
  | .flow => .s

def Root.last : Root → Sound
  | .smear => .p
  | .flow => .c

def Root.key : Root → String
  | .smear => "lip.smear"
  | .flow => "sic.flow"

structure Input where
  root : Root
  actor : Nat := 1
  event : Nat := 0
  facts : List (Nat × ActiveChoice.Fact) := []
  current : Option PastStems.Marker := none
  mode : AgreementEndings.Mode := .lung
  use : PastStems.Use := .agent

def Domain (i : Input) := i.mode = .lung ∧ i.use = .agent ∧ i.current = none

def Fruit (i : Input) :=
  ∃ f, (i.event, ActiveChoice.Fact.principal f i.actor) ∈ i.facts

def Indicated (i : Input) :=
  ∃ f, (i.event, ActiveChoice.Fact.principal f i.actor) ∈ i.facts ∧
    (i.event, ActiveChoice.Fact.cue f i.actor) ∈ i.facts

theorem reported {i : Input} (h : Indicated i) : Fruit i := by
  obtain ⟨f,h,_⟩ := h
  exact ⟨f,h⟩

def context (i : Input) : ActiveChoice.Query :=
  {stem := .plain .other,actor := i.actor,event := i.event,facts := i.facts,
   marks := [.svarita],next := .lung}

def forced (i : Input) := ActiveChoice.benefitMiddle ActiveChoice.marked (context i)
def optional (i : Input) := ActiveChoice.both ActiveChoice.explicitWord (context i)

theorem benefit (i : Input) :
    (forced i = true ↔ Fruit i ∧ ¬ Indicated i) ∧ (optional i = true ↔ Indicated i) := by
  have m : ActiveChoice.Middle (context i) := ⟨rfl,.inl ⟨9,rfl,by decide⟩⟩
  have b : ActiveChoice.MarkedBase (context i) := .inl (.head _)
  simp only [forced,optional,ActiveChoice.exactMarked.iff_spec,ActiveChoice.ForActor,
    ActiveChoice.exactWord.iff_spec,ActiveChoice.Explicit,m,b,true_or,or_true,and_true,
    true_and]
  simp only [ActiveChoice.VerbEvidence,ActiveChoice.WordEvidence,ActiveChoice.Has,
    context,Fruit,Indicated,true_and]

def residue (i : Input) : RemainingVoices.Residual :=
  ⟨{occurrence := i.event,facts := [],
    grounds := if forced i then [⟨i.event,0,.atmane,[]⟩] else []},
   {member := .ting 0}⟩

def voice (i : Input) : Pada → Bool
  | .para => RemainingVoices.defaultRun (residue i)
  | .middle => forced i || optional i

def Entitled (i : Input) : Pada → Prop
  | .para => ¬ Fruit i ∨ Indicated i
  | .middle => Fruit i

-- connects: Panini.Certified.ActiveChoice | Panini.Certified.RemainingVoices | voice_iff | Only verbal indication of the agent's principal benefit excludes the residual series.
theorem voice_iff (i : Input) (p : Pada) : voice i p = true ↔ Entitled i p := by
  classical
  have d : RemainingVoices.defaultRun (residue i) = true ↔ ¬ (Fruit i ∧ ¬ Indicated i) := by
    have a : RemainingVoices.acceptP (residue i).test := ⟨rfl,rfl,.inl ⟨0,rfl,by decide⟩⟩
    rw [RemainingVoices.exactResidual.iff_spec,RemainingVoices.defaultSpec,
      and_iff_left a,← (benefit i).1]
    cases h : forced i <;> simp [RemainingVoices.valid,residue,h]
  have hi : Indicated i → Fruit i := reported
  cases p <;> simp only [voice,Entitled,d,Bool.or_eq_true,(benefit i).1,(benefit i).2] <;>
    by_cases hf : Fruit i <;> by_cases he : Indicated i <;> simp_all

/-! ## Reopen precisely the refused slot

The denial retains cli. It does not itself install the general replacement.
The general grant must be rerun on the retained word, with its original
ending. The lexical grant of aṅ has priority over unqualified sic. -/

def vacant (i : Input) (p : Pada) : PastStems.Input :=
  {root := .lex i.root.key,gana := .tud,meaning := i.use,current := i.current,
   form := .vocalized [.c (String.singleton (B165.letter i.root.first))] .i
     [String.singleton (B165.letter i.root.last)],
   next := if i.mode == .lung then .lung p .third .sg else .other "outside"}

def install (x : PastStems.Input) (w : PastStems.Word) : PastStems.Input :=
  {x with root := w.source,preverbs := w.preverbs,current := some w.slot,next := w.next}

def placed (i : Input) (p : Pada) :=
  install (vacant i p) (PastStems.trial (vacant i p) .cli).out

def insert (i : Input) (p : Pada) :=
  i.use == .agent && PastStems.run PastStems.cli (PastStems.trial (vacant i p) .cli)

theorem insert_iff (i : Input) (p : Pada) : insert i p = true ↔ Domain i := by
  have g : PastStems.Gives (PastStems.trial (vacant i p) .cli) .cli :=
    (PastStems.shape_iff _ _ _ _ _).mp rfl
  rw [insert,Bool.and_eq_true,beq_iff_eq,PastStems.exactCli.iff_spec,PastStems.Cli,and_iff_left g]
  by_cases h : i.mode = .lung <;>
    simp [PastStems.Lung,Domain,PastStems.trial,vacant,h]

def restore (x : PastStems.Input) :=
  install x (PastStems.denial x .an).out

def replace (x : PastStems.Input) (m : PastStems.Marker) : Bool :=
  PastStems.run PastStems.lip (PastStems.trial x .an) &&
    ((m == .an) || (m == .sic &&
      PastStems.run PastStems.lipMiddle (PastStems.denial x .an) &&
      PastStems.run PastStems.sic (PastStems.trial (restore x) .sic)))

theorem priority (i : Input) (p : Pada) (m : PastStems.Marker) (d : Domain i) :
    replace (placed i p) m = true ↔ m = .an ∨ m = .sic ∧ p = .middle := by
  let x := placed i p
  have h : x.next = .lung p .third .sg := by
    change (vacant i p).next = _
    simp [vacant,d.1]
  have f : PastStems.LipFamily x := by
    change PastStems.LipFamily (placed i p)
    cases hr : i.root <;> simp [PastStems.LipFamily,placed,install,PastStems.trial,
      PastStems.execute,PastStems.shape,vacant,hr,Root.key]
  have a : PastStems.Agent x := .inl d.2.1
  have l : PastStems.run PastStems.lip (PastStems.trial x .an) = true :=
    (PastStems.exactLip.iff_spec _).mpr
      ⟨⟨⟨⟨p,.third,.sg,h⟩,rfl⟩,a⟩,f,(PastStems.shape_iff _ _ _ _ _).mp rfl⟩
  have v : PastStems.run PastStems.lipMiddle (PastStems.denial x .an) = true ↔
      p = .middle := by
    rw [PastStems.exactLipMiddle.iff_spec,PastStems.LipMiddle]
    constructor
    · rintro ⟨⟨_,_,u,n,k⟩,_⟩
      exact (PastStems.Following.lung.inj (h.symm.trans k)).1
    · intro eq
      exact ⟨⟨rfl,a,.third,.sg,eq ▸ h⟩,f,.inr ((PastStems.shape_iff _ _ _ _ _).mp rfl)⟩
  have s : PastStems.run PastStems.sic (PastStems.trial (restore x) .sic) = true :=
    (PastStems.exactSic.iff_spec _).mpr
      ⟨⟨⟨p,.third,.sg,h⟩,rfl⟩,(PastStems.shape_iff _ _ _ _ _).mp rfl⟩
  change replace x m = true ↔ _
  simp only [replace,l,s,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,v,true_and,and_true]

/-- A finite index for the three coherent voice and marker pairs. -/
inductive Route where
  | active | middle | sigmatic
  deriving DecidableEq

def Route.pada : Route → Pada
  | .active => .para
  | _ => .middle

def Route.mark : Route → PastStems.Marker
  | .sigmatic => .sic
  | _ => .an

theorem exhaustive (i : Input) (p : Pada) (m : PastStems.Marker) (d : Domain i) :
    replace (placed i p) m = true ↔ ∃ b : Route, p = b.pada ∧ m = b.mark := by
  rw [priority i p m d]
  constructor
  · rintro (rfl | ⟨rfl,rfl⟩)
    · cases p
      · exact ⟨.active,rfl,rfl⟩
      · exact ⟨.middle,rfl,rfl⟩
    · exact ⟨.sigmatic,rfl,rfl⟩
  · rintro ⟨b,rfl,rfl⟩
    cases b <;> decide

def select (i : Input) (b : Route) :=
  insert i b.pada && voice i b.pada && replace (placed i b.pada) b.mark

def Eligible (i : Input) (b : Route) := Domain i ∧ Entitled i b.pada

-- connects: Panini.Certified.ActiveChoice | Panini.Certified.PastStems | select_iff | The choice of pada controls whether withdrawing aṅ can release cli for sic.
theorem select_iff (i : Input) (b : Route) : select i b = true ↔ Eligible i b := by
  simp only [select,Bool.and_eq_true,insert_iff,voice_iff,Eligible]
  exact and_iff_left_of_imp fun h => (exhaustive i _ _ h.1).mpr ⟨b,rfl,rfl⟩

structure Edge where
  root : Root
  route : Route
  deriving DecidableEq

def paths (i : Input) := [Route.active,.middle,.sigmatic].filter (select i)

theorem paths_iff (i : Input) (b : Route) : b ∈ paths i ↔ Eligible i b := by
  have : b ∈ [Route.active,.middle,.sigmatic] := by cases b <;> decide
  rw [paths,List.mem_filter,and_iff_right this,select_iff]

def opening : Pass Input Route Edge where
  accepts := Domain
  allows i b e := Eligible i b ∧ e = ⟨i.root,b⟩
  run i := (paths i).map fun b => (b,⟨i.root,b⟩)
  checked i b e := by
    simp only [List.mem_map,paths_iff,Prod.mk.injEq]
    constructor
    · rintro ⟨_,h,rfl,rfl⟩
      exact ⟨h,rfl⟩
    · rintro ⟨h,rfl⟩
      exact ⟨b,h,rfl,rfl⟩
  progress i := by
    constructor
    · intro d
      by_cases h : Fruit i
      · exact ⟨.middle,_,⟨d,h⟩,rfl⟩
      · exact ⟨.active,_,⟨d,.inl h⟩,rfl⟩
    · rintro ⟨_,_,⟨h,_⟩,_⟩
      exact h

/-! ## The sign has two channels

Remove pronunciation-only i before parsing sic. Its actual onset s
enters the kit test. For aṅ the lost final marker already blocks guṇa.
The sole possible guṇa trial for the two stems changes i to e. -/

def teaching : PastStems.Marker → List B008.Phone
  | .an => [B008.oral .a,.c (.stop .velar .nasal)]
  | .sic => [.c .s,.c (.stop .palatal .voiceless)]
  | _ => []

def log (e : Edge) := Markers.parse (.affix false false) (teaching e.route.mark)
def body (e : Edge) := Markers.spell (Markers.audible (log e))
def deleted (e : Edge) := Markers.spell (Markers.deleted (log e))

theorem channels (e : Edge) :
    Markers.source (log e) = teaching e.route.mark ∧
    ((e.route.mark = .an ∧ body e = "a" ∧ deleted e = "ṅ") ∨
     (e.route.mark = .sic ∧ body e = "s" ∧ deleted e = "c")) := by
  refine ⟨(Markers.accounting _ _).1,?_⟩
  rcases e with ⟨r,b⟩
  cases b <;> first | exact .inl ⟨rfl,rfl,rfl⟩ | exact .inr ⟨rfl,rfl,rfl⟩

def request (e : Edge) : Retention.Request :=
  {left := [some ⟨.other,e.root.first,[.i,e.root.last],.other⟩],
   suffix := if e.route.mark == .sic then .sic else .other,
   front := if body e == "s" then .ordinary .s else .ordinary .a,
   pada := if e.route.pada == .middle then some .atmane else some .parasmai,
   result := .asK}

def kit (e : Edge) := Retention.finite Retention.closedIk [.asK] (request e)

def marks (e : Edge) : List VerbAlternation.Mark :=
  if deleted e == "ṅ" then [.ng] else if kit e then [.k] else []

def trial (e : Edge) : VerbAlternation.Site :=
  {left := [B165.letter e.root.first],trial := 'i',right := [B165.letter e.root.last],
   a := {cls := .ardha,text := (body e).toList,marks := marks e},
   out := [B165.letter e.root.first,'e',B165.letter e.root.last]}

def nucleus (e : Edge) : Sound :=
  if VerbAlternation.internalRun (trial e) then .e else .i

theorem inherited (r : Root) :
    Retention.finiteSpec Retention.Closed (request ⟨r,.sigmatic⟩) := by
  apply (Retention.exactClosedMiddle.iff_spec _).mp
  cases r <;> rfl

-- connects: Panini.Certified.Retention | Panini.Certified.VerbAlternation | grade | The middle sic inherits kit before the penultimate grade decision, while aṅ contributes its own ṅ.
theorem grade (e : Edge) : nucleus e = .i := by
  have blocked : ¬ VerbAlternation.Free (trial e).a := by
    intro h
    obtain ⟨_,nk,_,nn,_⟩ := h
    obtain ⟨_,(⟨_,_,n⟩|⟨s,_,c⟩)⟩ := channels e
    · apply nn
      change VerbAlternation.Mark.ng ∈ marks e
      simp [marks,n]
    · have k : kit e = true := by
        apply (Retention.exactClosedMiddle.iff_spec _).mpr
        rcases e with ⟨r,b⟩
        cases b <;> first | exact inherited r | contradiction
      apply nk
      change VerbAlternation.Mark.k ∈ marks e
      simp [marks,c,k]
  exact if_neg fun h => blocked ((VerbAlternation.exactInternal.iff_spec _).mp h).1

/-! ## The outer edges of the word -/

def pending : AgreementEndings.Pending := ⟨.lung,.original ⟨.parasmai,.third,.sg⟩⟩

def validEnding (p : Pada) :=
  let cell : AgreementEndings.Cell :=
    ⟨.lung,if p == .para then .para else .atma,.prathama,.sg⟩
  AgreementEndings.test AgreementEndings.assign
    ⟨cell,Markers.spell (Markers.source
      (Markers.ending (if p == .para then .parasmai else .atmane) .praSg))⟩ &&
  match p with
  | .para => AgreementEndings.test AgreementEndings.loseI ⟨pending,[.t]⟩
  | .middle => Markers.baseText .atmane .praSg == "ta"

theorem ending_ok (p : Pada) : validEnding p = true := by
  unfold validEnding
  cases p <;> simp only [Bool.and_eq_true,AgreementEndings.exactTing.iff_spec]
  · refine ⟨⟨by decide,rfl⟩,(AgreementEndings.exactSecondaryI.iff_spec _).mpr ?_⟩
    exact ⟨by decide,⟨.parasmai,.third,.sg⟩,rfl,by decide,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨⟨by decide,rfl⟩,rfl⟩

def past (e : Edge) : StemChanges.Past :=
  let a := B165.letter e.root.first
  let tail := [B165.letter (nucleus e),B165.letter e.root.last] ++ (body e).toList
  ⟨.lung,.other,a,tail,('a' :: a :: tail,some 0)⟩

theorem augmented (e : Edge) : StemChanges.addPast 'a' (past e) = true :=
  (StemChanges.exactPast.iff_spec _).mpr ⟨.inl rfl,rfl,rfl⟩

def left (e : Edge) : B186.Before :=
  .anga [.basic .a,.basic e.root.first,.basic (nucleus e)] (.basic e.root.last)

def right (e : Edge) : B186.After :=
  .suffix (.basic .t) (if e.route.pada == .middle then [.basic .a] else [])

def junction (e : Edge) : FinalConsonants.Sigmatic :=
  ⟨left e,if e.route.mark == .sic then .sic else .other,right e⟩

def joined (e : Edge) : List Form :=
  if validEnding e.route.pada && StemChanges.addPast 'a' (past e) then
    if body e == "a" then [(left e).sounds ++ .basic .a :: (right e).sounds]
    else if body e == "s" then FinalConsonants.dropS .between (junction e)
    else []
  else []

def bare (e : Edge) : Form :=
  [.basic .a,.basic e.root.first,.basic .i,.basic e.root.last]

def after : Route → Form
  | .active => [.basic .a,.basic .t]
  | .middle => [.basic .a,.basic .t,.basic .a]
  | .sigmatic => [.basic .t,.basic .a]

def beforeCu (e : Edge) := bare e ++ after e.route

theorem bare_eq (e : Edge) : (left e).sounds = bare e := by
  rw [left,grade]
  rfl

theorem loss_iff (r : Root) (z : Form) :
    z ∈ FinalConsonants.dropS .between (junction ⟨r,.sigmatic⟩) ↔
      z = beforeCu ⟨r,.sigmatic⟩ := by
  let e : Edge := ⟨r,.sigmatic⟩
  have source : (junction e).source = .sic := rfl
  have env : FinalConsonants.environment .between (junction e).left (junction e).right :=
    ⟨_,_,_,_,rfl,rfl,by cases r <;> decide,by decide⟩
  have data := (FinalConsonants.test_iff (FinalConsonants.dropS .between)
    ⟨junction e,z⟩).symm.trans (FinalConsonants.exactBetween.iff_spec _)
  change z ∈ FinalConsonants.dropS .between (junction e) ↔ z = beforeCu e
  rw [data]
  change ((junction e).source = .sic ∧
    FinalConsonants.environment .between (junction e).left (junction e).right ∧
    z = (left e).sounds ++ (right e).sounds) ↔ _
  rw [and_iff_right source,and_iff_right env,bare_eq]
  rfl

-- connects: Panini.Certified.AgreementEndings | Panini.Certified.FinalConsonants | joined_iff | The validated t or ta determines the right context. The retained a of aṅ separates the root and ending, while middle sic loses s between jhal sounds.
theorem joined_iff (e : Edge) (z : Form) : z ∈ joined e ↔ z = beforeCu e := by
  simp only [joined,ending_ok,augmented,Bool.and_self,if_true,bare_eq]
  rcases e with ⟨r,b⟩
  cases b
  · exact List.mem_singleton
  · exact List.mem_singleton
  · exact loss_iff r z

/-- Read the actual segment after the coda on the post-loss string.
There is just one palatal and thus one candidate velar in this domain. -/
def contact (r : Root) (z : Form) : ConsonantChoice.Contact :=
  {x := r.last,right := (z.drop 4).map B186.Phone.base,padaEnd := false,
   root := some (if r = .smear then "lip" else "sic"),out := .k}

def write (r : Root) (z : Form) : String :=
  let q := contact r z
  let finalSound := if ConsonantChoice.cu q then q.out else q.x
  String.mk (((z.take 3).map B186.Phone.base ++ finalSound :: q.right).map B165.letter)

def Coda (e : Edge) : Sound :=
  if e.root = .flow ∧ e.route = .sigmatic then .k else e.root.last

theorem contact_iff (e : Edge) :
    ConsonantChoice.CuSpec (contact e.root (beforeCu e)) ↔
      e.root = .flow ∧ e.route = .sigmatic := by
  rw [← ConsonantChoice.exactCu.iff_spec]
  rcases e with ⟨r,b⟩
  cases r <;> cases b <;> decide

def text (e : Edge) : String :=
  String.mk (([Sound.a,e.root.first,.i,Coda e] ++
    (after e.route).map B186.Phone.base).map B165.letter)

-- connects: Panini.Certified.FinalConsonants | Panini.Certified.ConsonantChoice | spell | Post-loss contact changes the final c of sic to k only when the ending follows directly.
theorem spell (e : Edge) {z : Form} (h : z ∈ joined e) : write e.root z = text e := by
  rw [(joined_iff e z).mp h]
  have test := (ConsonantChoice.exactCu.iff_spec _).trans (contact_iff e)
  unfold write
  simp only [test]
  rfl

def closing : Pass Edge Form String where
  accepts _ := True
  allows e z s := z = beforeCu e ∧ s = text e
  run e := (joined e).map fun z => (z,write e.root z)
  checked e z s := by
    simp only [List.mem_map,Prod.mk.injEq]
    constructor
    · rintro ⟨w,h,rfl,rfl⟩
      exact ⟨(joined_iff _ _).mp h,spell _ h⟩
    · rintro ⟨rfl,rfl⟩
      have h := (joined_iff e (beforeCu e)).mpr rfl
      exact ⟨_,h,rfl,spell e h⟩
  progress e := iff_of_true trivial ⟨_,_,rfl,rfl⟩

def process := opening.chain closing (fun _ _ _ _ => trivial)
def run (i : Input) := process.outputs i

/-- This criterion mentions only independent event evidence and the
three potential shapes of the completed word. It contains no slot
tests, route enumeration, intermediate forms or marker decisions. -/
def Reading (i : Input) (s : String) :=
  let a := if i.root = .smear then "alip" else "asic"
  Domain i ∧
    (((¬ Fruit i ∨ Indicated i) ∧ s = a ++ "at") ∨
     (Fruit i ∧ (s = a ++ "ata" ∨
       s = if i.root = .smear then "alipta" else "asikta")))

-- connects: Panini.Certified.PastStems | Panini.Certified.ConsonantChoice | run_iff | The lexical aṅ grant and its middle alternative reach distinct words through the surviving sign and the resulting root junction.
theorem run_iff (i : Input) (s : String) : s ∈ run i ↔ Reading i s := by
  rw [run,Pass.realizes]
  change (∃ t : Route × Edge × Form,
    (Eligible i t.1 ∧ t.2.1 = ⟨i.root,t.1⟩) ∧
    t.2.2 = beforeCu t.2.1 ∧ s = text t.2.1) ↔ _
  have a : text ⟨i.root,.active⟩ =
      (if i.root = .smear then "alip" else "asic") ++ "at" := by cases i.root <;> rfl
  have m : text ⟨i.root,.middle⟩ =
      (if i.root = .smear then "alip" else "asic") ++ "ata" := by cases i.root <;> rfl
  have k : text ⟨i.root,.sigmatic⟩ =
      (if i.root = .smear then "alipta" else "asikta") := by cases i.root <;> rfl
  constructor
  · rintro ⟨⟨b,e,z⟩,⟨⟨d,p⟩,he⟩,_,hs⟩
    change e = ⟨i.root,b⟩ at he
    subst e
    refine ⟨d,?_⟩
    cases b
    · exact .inl ⟨p,hs.trans a⟩
    · exact .inr ⟨p,.inl (hs.trans m)⟩
    · exact .inr ⟨p,.inr (hs.trans k)⟩
  · rintro ⟨d,⟨p,h⟩ | ⟨p,h|h⟩⟩
    · exact ⟨⟨.active,⟨i.root,.active⟩,beforeCu ⟨i.root,.active⟩⟩,⟨⟨d,p⟩,rfl⟩,rfl,h.trans a.symm⟩
    · exact ⟨⟨.middle,⟨i.root,.middle⟩,beforeCu ⟨i.root,.middle⟩⟩,⟨⟨d,p⟩,rfl⟩,rfl,h.trans m.symm⟩
    · exact ⟨⟨.sigmatic,⟨i.root,.sigmatic⟩,beforeCu ⟨i.root,.sigmatic⟩⟩,⟨⟨d,p⟩,rfl⟩,rfl,h.trans k.symm⟩

theorem progress (i : Input) : Domain i ↔ ∃ s, s ∈ run i := by
  simp only [run,Pass.realizes]
  exact (process.progress i).trans exists_comm

theorem every_branch (i : Input) (b : Route) (h : Eligible i b) :
    ((b,⟨i.root,b⟩,beforeCu ⟨i.root,b⟩),text ⟨i.root,b⟩) ∈ process.run i :=
  (process.checked _ _ _).mpr ⟨⟨h,rfl⟩,rfl,rfl⟩

/-- Two acyclic passes. The ledger scans terminate structurally.
The bounded candidate filter never duplicates a path for repeated reports.
The second pass has a single residue for every selected path. -/
theorem bound (i : Input) : (run i).length ≤ 3 := by
  have one (e : Edge) : closing.outputs e = [text e] := by
    rcases e with ⟨r,b⟩
    cases r <;> cases b <;> rfl
  rw [run,process,Pass.outputs_chain]
  have same (es : List Edge) : (es.flatMap closing.outputs).length = es.length := by
    induction es with
    | nil => rfl
    | cons e es ih => simp [one,ih]
  rw [same,Pass.outputs,List.length_map]
  change ((paths i).map (fun b => (b,Edge.mk i.root b))).length ≤ 3
  rw [List.length_map]
  exact List.length_filter_le _ _

private def self (r : Root) : Input :=
  {root := r, facts := [(0,.principal 7 1)]}

example : run {root := .smear} = ["alipat"] ∧
    run {root := .flow} = ["asicat"] := by decide

example : run (self .smear) = ["alipata","alipta"] ∧
    run (self .flow) = ["asicata","asikta"] := by decide

example : run {root := .flow, facts := [(0,.principal 7 1),(0,.cue 7 1)]} =
    ["asicat","asicata","asikta"] := by decide

example : run {root := .flow, facts := [(0,.principal 7 1),(1,.cue 7 1),(0,.cue 8 1)]} =
    ["asicata","asikta"] ∧
    run {root := .smear, facts := [(0,.incidental 7 1),(0,.principal 8 2)]} =
    ["alipat"] := by decide

example : "asicta" ∉ run (self .flow) ∧ "asikata" ∉ run (self .flow) ∧
    "asekta" ∉ run (self .flow) ∧ "alipsta" ∉ run (self .smear) ∧
    run {self .flow with current := some .cli} = [] ∧
    run {self .smear with mode := .lang} = [] ∧
    run {self .flow with use := .object} = [] := by decide

end Panini.Whole.AoristStem
