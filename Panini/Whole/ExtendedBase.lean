import Panini.Certified.ClassMarkers
import Panini.Certified.Absolutives
import Panini.Whole.PerfectAux

/-!
# Which host can give its ending to an auxiliary?

Choose a base first. A nominal wish has one analytic branch shared by
two affix choices. In comparison an agent standard can change its final
s. Other nominal sources depend on the action and the semantic relation.
In intensive formation the motion veto targets yaṅ alone. For āya,
īyaṅ and ṇiṅ derive the possibility of *omitting* the extension from
the intended personal ending before building any new root.

The second pass tests ām on the resulting host. A sanādi history and
an immediate lexical identity are different evidence. In particular
the special ungraded vidām of knowing does not pass through a surviving
extension. We compare the perfect and imperative, retaining the direct
alternatives of vid. For the perfect reuse PerfectAux's loss of the old
ending and selection of a finite bearer. The imperative keeps its own
person and number on kṛñ. No transfer of a selected voice is implied.

Readings follow Certified.RootFormation and Certified.ClassMarkers,
including Bhaṭṭoji on 3.1.11, the motion restriction in Nyāsa on 23,
and the sanādi reading of pratyaya on 35.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.23.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.31.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.115.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.40.htm

Scope is one analyzed base, before marker loss, copying, inflection or
junction. Root keys identify entries and meanings. The nominal host is
recorded separately from any preverb. For the intensive exclude 3.1.24
and independent luk. For ām compare just 35, the vid portion of 38 and
41. A deferred base is left for other constructions. It is neither a
licensed simple perfect nor a prohibition. Syntax receives paraphrases.
Use the ordinary prospective classification, before independent Vedic
variation. The register test on 35 is a test on its local proposal.
-/

namespace Panini.Whole.ExtendedBase
open Certified RootFormation Batch

/-! ## Nominal and intensive sources -/

def wishes (c : Context) :=
  nominalWish c ++ (alsoKamyac c).filter (· == .add c.word .kamyac) ++
    objectLike c ++ agentLike c

def Wish (c : Context) (s : Step) :=
  (Own c ∧ (s = .analytic ∨ s = .add c.word .kyac ∨ s = .add c.word .kamyac)) ∨
  (Compared .object c ∧ OptionOf c.word .kyac s) ∨
  (Compared .agent c ∧ (s = .analytic ∨ ∃ y, AgentStem c.word y ∧ s = .add y .kyan))

theorem wishes_iff (c : Context) (s : Step) : s ∈ wishes c ↔ Wish c s := by
  have link (f : Context → List Step) : s ∈ f c ↔ run f ⟨c,s⟩ = true :=
    (run_iff f ⟨c,s⟩).symm
  simp only [wishes,List.mem_append,List.mem_filter,link,beq_iff_eq,
    exactOwn.iff_spec,exactKamyac.iff_spec,exactObject.iff_spec,exactAgent.iff_spec,
    ownKyac,ownAlternatives,objectLikeSpec,agentLikeSpec,Wish,OptionOf,or_assoc]
  by_cases h : s = .add c.word .kamyac
  · simp [h]
  · simp [h,or_comm (a := s = .analytic)]

def deeds (x : Scene) := difficult x ++ produce x ++ respect x ++ gather x

def Deed (x : Scene) (s : Step) :=
  difficulty ⟨x,s⟩ ∨ production ⟨x,s⟩ ∨ respectSpec ⟨x,s⟩ ∨ gatherSpec ⟨x,s⟩

theorem deeds_iff (x : Scene) (s : Step) : s ∈ deeds x ↔ Deed x s := by
  have link (f : Scene → List Step) : s ∈ f x ↔ run f ⟨x,s⟩ = true :=
    (run_iff f ⟨x,s⟩).symm
  simp only [deeds,List.mem_append,link,exactDifficult.iff_spec,exactProduction.iff_spec,
    exactRespect.iff_spec,exactGather.iff_spec,Deed,or_assoc]

def intensive (r : String) (x : ClassMarkers.Intensive) : List Step :=
  let host : ClassMarkers.Host := ⟨r,[]⟩
  let ordinary := ClassMarkers.general host x
  let restriction := ClassMarkers.motion host x
  whenTrue (restriction.contains (.attach "yaṅ") ||
    (ordinary.contains (.attach "yaṅ") && !restriction.contains (.veto "yaṅ")))
    [.add r .yan] ++ whenTrue (ordinary.contains .pass) [.analytic]

def Intensive (r : String) (x : ClassMarkers.Intensive) (s : Step) :=
  (x.motion = true ∧ x.sense = .crookedMotion ∧ s = .add r .yan) ∨
  (ClassMarkers.Shape x.sounds ∧ ClassMarkers.IntensiveUse ⟨r,[]⟩ x ∧
    (s = .analytic ∨ (x.motion = false ∧ s = .add r .yan)))

theorem intensive_iff (r : String) (x : ClassMarkers.Intensive) (s : Step) :
    s ∈ intensive r x ↔ Intensive r x s := by
  let h : ClassMarkers.Host := ⟨r,[]⟩
  have link (f : ClassMarkers.Host → ClassMarkers.Intensive → List ClassMarkers.Choice)
      (a : ClassMarkers.Choice) :
      (f h x).contains a = true ↔ ClassMarkers.run f ⟨h,x,h,a⟩ = true := by
    simp [ClassMarkers.run_iff,ClassMarkers.same,ClassMarkers.answer]
  have veto :
      (!(ClassMarkers.motion h x).contains (.veto "yaṅ")) = true ↔
        ¬(x.motion = true ∧ ClassMarkers.IntensiveUse h x) := by
    rw [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,link ClassMarkers.motion,ClassMarkers.exactMotion.iff_spec]
    simp [ClassMarkers.Motion,ClassMarkers.same,ClassMarkers.answer]
  unfold h at veto
  unfold intensive
  simp only [List.mem_append,available,List.mem_singleton,Bool.or_eq_true,Bool.and_eq_true,
    veto,link,ClassMarkers.exactIntensive.iff_spec,
    ClassMarkers.exactMotion.iff_spec,ClassMarkers.Motion,ClassMarkers.General,
    ClassMarkers.same,ClassMarkers.answer]
  cases m : x.motion <;>
    by_cases u : ClassMarkers.IntensiveUse ⟨r,[]⟩ x <;>
    simp [Intensive,h,m,u,and_assoc,and_or_left,or_comm,or_assoc,or_left_comm]

/-! ## A prospective ending and the option before attachment -/

inductive Mood where | perfect | imperative
  deriving DecidableEq

structure Aim where
  mood : Mood
  slot : B063.Slot
  recital : Recital := .speech

def intended (t : Aim) : Bool :=
  let mode : Absolutives.Mode := if t.mood == .perfect then .lit else .lot
  Absolutives.overrideAt .lit
    {basis := .dhatoh,personal := some (mode,t.slot),markers := [],out := [.ardhadhatuka]}

theorem intended_iff (t : Aim) : intended t = true ↔ t.mood = .perfect := by
  cases h : t.mood <;> simp [intended,Absolutives.exactPerfect.iff_spec,Absolutives.Override,h]

/-- The rule for omission supplies only the extra bare branch. The
three positive grants supply the extensions themselves in both moods. -/
def extensions (x : Selection) :=
  choose .aya x ++ choose .iyan x ++ choose .nin x ++
    whenTrue (run alternativesBefore ⟨x,.bare⟩) [.bare]

def ExtensionOf (x : Selection) (a : Extension) :=
  (Aya x ∧ a = .affixed .aya) ∨ (Iyan x ∧ a = .affixed .iyan) ∨
  (Nin x ∧ a = .affixed .nin) ∨
  (x.ardhadhatuka = true ∧ (Aya x ∨ Iyan x ∨ Nin x) ∧ a = .bare)

theorem extensions_iff (x : Selection) (a : Extension) :
    a ∈ extensions x ↔ ExtensionOf x a := by
  have link (k : Affix) : a ∈ choose k x ↔ run (choose k) ⟨x,a⟩ = true :=
    (run_iff _ ⟨x,a⟩).symm
  simp [extensions,link,available,exactAya.iff_spec,exactIyan.iff_spec,
    exactKam.iff_spec,exactOmission.iff_spec,ayaSpec,iyanSpec,ninSpec,omissionSpec,
    ExtensionOf,and_assoc,or_assoc]

def entry : Entry → String
  | .gupu => "gupū" | .dhup => "dhūp" | .vicch => "vicch"
  | .panRetroflex => "paṇ" | .panDental => "pan" | .rt => "ṛt"
  | .kam => "kam" | .other => "other"

inductive Source where
  | comparison (x : Context)
  | action (x : Scene)
  | intensive (key : String) (x : ClassMarkers.Intensive)
  | extend (r : Entry) (u : Use)
  | primary (key : String)

inductive Base where
  | phrase
  | plain (w : String)
  | derived (w : String) (a : Affix)
  deriving DecidableEq

def readStep : Step → Base
  | .analytic => .phrase
  | .add w a => .derived w a

def readExtension (r : Entry) : Extension → Base
  | .bare => .plain (entry r)
  | .affixed a => .derived (entry r) a

def bases (t : Aim) : Source → List Base
  | .comparison x => (wishes x).map readStep
  | .action x => (deeds x).map readStep
  | .intensive k x => (intensive k x).map readStep
  | .extend r u => (extensions ⟨r,u,intended t⟩).map (readExtension r)
  | .primary w => [.plain w]

def Selected (t : Aim) (i : Source) (b : Base) : Prop :=
  match i with
  | .comparison x => ∃ s, Wish x s ∧ readStep s = b
  | .action x => ∃ s, Deed x s ∧ readStep s = b
  | .intensive k x => ∃ s, Intensive k x s ∧ readStep s = b
  | .extend r u =>
    let x : Selection := ⟨r,u,false⟩
    (Aya x ∧ b = .derived (entry r) .aya) ∨ (Iyan x ∧ b = .derived (entry r) .iyan) ∨
    (Nin x ∧ b = .derived (entry r) .nin) ∨
    (t.mood = .perfect ∧ (Aya x ∨ Iyan x ∨ Nin x) ∧ b = .plain (entry r))
  | .primary w => b = .plain w

theorem bases_iff (t : Aim) (i : Source) (b : Base) :
    b ∈ bases t i ↔ Selected t i b := by
  cases i with
  | extend r u =>
    simp only [bases,List.mem_map,extensions_iff,ExtensionOf,Selected,intended_iff,
      Aya,Iyan,Nin,and_assoc]
    constructor
    · rintro ⟨a,(⟨h,rfl⟩|⟨h,k,rfl⟩|⟨h,k,rfl⟩|⟨h,k,rfl⟩),rfl⟩
      · exact .inl ⟨h,rfl⟩
      · exact .inr (.inl ⟨h,k,rfl⟩)
      · exact .inr (.inr (.inl ⟨h,k,rfl⟩))
      · exact .inr (.inr (.inr ⟨h,k,rfl⟩))
    · rintro (⟨h,rfl⟩|⟨h,k,rfl⟩|⟨h,k,rfl⟩|⟨h,k,rfl⟩)
      · exact ⟨_,.inl ⟨h,rfl⟩,rfl⟩
      · exact ⟨_,.inr (.inl ⟨h,k,rfl⟩),rfl⟩
      · exact ⟨_,.inr (.inr (.inl ⟨h,k,rfl⟩)),rfl⟩
      · exact ⟨_,.inr (.inr (.inr ⟨h,k,rfl⟩)),rfl⟩
  | _ => simp [bases,Selected,wishes_iff,deeds_iff,intensive_iff]

/-! ## The two ām environments

A primary input uses the resolved key of an already recognized root.
A derived input retains the lexical key inside the complex. Only the
entire complex is compared to a lexical root for a special grant. -/

def know := plainRoot "vid.know"
def sound := plainRoot "kās.sound"

def perfectInput (t : Aim) (w : Complex) : Perfect :=
  {frame := ⟨w,w.history.isEmpty,if t.mood == .perfect then .lit else .lot⟩
   entry := if w == know then .vidKnow else if w == sound then .kasSound else .other
   register := t.recital}

def routes (t : Aim) (w : Complex) :=
  generalAm (perfectInput t w) ++ optionalAm (perfectInput t w)

def Route (t : Aim) (w : Complex) (r : PerfectRoute) :=
  t.mood = .perfect ∧
   (((t.recital = .speech ∨ t.recital = .brahmana) ∧ (w = sound ∨ FinalSanadi w) ∧
      r = .periphrastic w false none) ∨
    (w = know ∧ (r = .ordinary w ∨ r = .periphrastic w true none)))

theorem routes_iff (t : Aim) (w : Complex) (r : PerfectRoute) :
    r ∈ routes t w ↔ Route t w r := by
  have link (f : Perfect → List PerfectRoute) :
      r ∈ f (perfectInput t w) ↔ run f ⟨perfectInput t w,r⟩ = true :=
    (run_iff _ ⟨perfectInput t w,r⟩).symm
  rw [routes,List.mem_append,link,link,exactGeneralAm.iff_spec,exactOptionalAm.iff_spec]
  have h : PerfectContext (perfectInput t w) ↔
      (w.history = [] ∨ FinalSanadi w) ∧ t.mood = .perfect := by
    cases m : t.mood <;> simp [PerfectContext,Verbal,perfectInput,m]
  simp only [generalSpec,optionalSpec,h,Route]
  by_cases v : w = know
  · subst w
    simp [perfectInput,know,sound,plainRoot,FinalSanadi]
  by_cases k : w = sound
  · subst w
    simp [perfectInput,know,sound,plainRoot]
  by_cases g : FinalSanadi w <;> simp [perfectInput,v,k,g,and_assoc]

def agreement (t : Aim) (m : String) : ClassMarkers.Ending :=
  ⟨m,match t.slot.person with
      | .first => .speaker | .second => .addressee | .third => .other,
    match t.slot.count with
      | .sg => .one | .du => .two | .pl => .many⟩

def commands (t : Aim) (w : Complex) :=
  if w.history.isEmpty then
    ClassMarkers.know ⟨w.base,[]⟩ (agreement t (if t.mood == .imperative then "loṭ" else "liṭ"))
  else []

def Command (t : Aim) (w : Complex) (c : ClassMarkers.Construction) :=
  w = know ∧ t.mood = .imperative ∧
    (c = .direct (agreement t "loṭ") ∨ c = .complex "vidām" none "kṛñ" (agreement t "loṭ"))

theorem commands_iff (t : Aim) (w : Complex) (c : ClassMarkers.Construction) :
    c ∈ commands t w ↔ Command t w c := by
  have link (h : ClassMarkers.Host) (e : ClassMarkers.Ending) :
      c ∈ ClassMarkers.know h e ↔ ClassMarkers.run ClassMarkers.know ⟨h,e,h,c⟩ = true := by
    simp [ClassMarkers.run_iff,ClassMarkers.same,ClassMarkers.answer]
  rcases w with ⟨k,hs⟩
  cases m : t.mood <;> cases hs <;>
    simp [commands,Command,m,link,ClassMarkers.exactKnow.iff_spec,ClassMarkers.Know,
      ClassMarkers.same,ClassMarkers.answer,agreement,know,plainRoot]

inductive Result where
  | paraphrase
  | deferred (w : Complex)
  | perfect (r : PerfectRoute) (b : PerfectAux.Bearer)
  | imperative (w : Complex) (c : ClassMarkers.Construction)
  deriving DecidableEq

def constructions (t : Aim) (w : Complex) : List Result :=
  ((routes t w).flatMap fun r => (PerfectAux.seats r).map (Result.perfect r)) ++
    (commands t w).map (Result.imperative w)

def Construction (t : Aim) (w : Complex) (z : Result) : Prop :=
  (∃ r b, Route t w r ∧ PerfectAux.Seat r b ∧ z = .perfect r b) ∨
  (∃ c, Command t w c ∧ z = .imperative w c)

theorem constructions_iff (t : Aim) (w : Complex) (z : Result) :
    z ∈ constructions t w ↔ Construction t w z := by
  simp only [constructions,Construction,List.mem_append,List.mem_flatMap,List.mem_map,
    routes_iff,commands_iff,PerfectAux.seats_iff]
  constructor
  · rintro (⟨r,h,b,hb,rfl⟩|⟨c,h,rfl⟩)
    · exact .inl ⟨r,b,h,hb,rfl⟩
    · exact .inr ⟨c,h,rfl⟩
  · rintro (⟨r,b,h,hb,rfl⟩|⟨c,h,rfl⟩)
    · exact .inl ⟨r,h,b,hb,rfl⟩
    · exact .inr ⟨c,h,rfl⟩

/-- Keep a legitimate host with no local construction. This differs
both from failure to form a base and from a return to syntax. -/
def continueWith (t : Aim) (w : Complex) :=
  let xs := constructions t w
  if xs.isEmpty then [.deferred w] else xs

def Continues (t : Aim) (w : Complex) (z : Result) :=
  Construction t w z ∨ ((¬∃ y, Construction t w y) ∧ z = .deferred w)

theorem continues_iff (t : Aim) (w : Complex) (z : Result) :
    z ∈ continueWith t w ↔ Continues t w z := by
  simp only [continueWith,Continues,← constructions_iff]
  cases constructions t w with
  | nil => simp
  | cons a xs => simp

def root : Status → Option Complex
  | .dhatu w => some w
  | .other => none

def onward (t : Aim) : Base → List Result
  | .phrase => [.paraphrase]
  | .plain w => continueWith t (plainRoot w)
  | .derived w a =>
    ((giveStatus ⟨w,[.localAffix a]⟩).filterMap root).flatMap (continueWith t)

def Continuation (t : Aim) (b : Base) (z : Result) : Prop :=
  match b with
  | .phrase => z = .paraphrase
  | .plain w => Continues t (plainRoot w) z
  | .derived w a => Continues t ⟨w,[.localAffix a]⟩ z

theorem onward_iff (t : Aim) (b : Base) (z : Result) :
    z ∈ onward t b ↔ Continuation t b z := by
  cases b with
  | phrase => exact List.mem_singleton
  | plain w => exact continues_iff _ _ _
  | derived w a =>
    let host : Complex := ⟨w,[.localAffix a]⟩
    have only (v : Status) : v ∈ giveStatus host ↔ v = .dhatu host := by
      have live : FinalSanadi host := ⟨[],a,rfl⟩
      rw [← show run giveStatus ⟨host,v⟩ = true ↔ v ∈ giveStatus host from run_iff _ _,
        exactRoot.iff_spec]
      exact and_iff_right live
    change z ∈ ((giveStatus host).filterMap root).flatMap (continueWith t) ↔
      Continues t host z
    simp [List.mem_flatMap,List.mem_filterMap,only,root,continues_iff]

def derive (t : Aim) (i : Source) :=
  (bases t i).flatMap fun b => (onward t b).map (b, ·)

-- connects: Panini.Certified.ClassMarkers | Panini.Certified.RootFormation | derive_iff | The motion veto preserves the paraphrase but removes the intensive history that would have supplied a host for ām.
-- connects: Panini.Certified.Absolutives | Panini.Certified.RootFormation | derive_iff | The prospective perfect permits omission while retained āya, īyaṅ and ṇiṅ feed the general perfect grant.
-- connects: Panini.Certified.RootFormation | Panini.Certified.RootChanges | derive_iff | Only the periphrastic perfect gives up its original ending and supplies the three auxiliary bearers.
theorem derive_iff (t : Aim) (i : Source) (b : Base) (z : Result) :
    (b,z) ∈ derive t i ↔ Selected t i b ∧ Continuation t b z := by
  simp [derive,List.mem_flatMap,bases_iff,onward_iff]

/-- On a surviving attachment there is no path through the protected
vidām, even if the original lexical key was vid.know. Recover every
condition for a perfect and the identity of its allowed bearers. -/
theorem derived_perfect (t : Aim) (i : Source) (k : String) (a : Affix)
    (r : PerfectRoute) (b : PerfectAux.Bearer) :
    (.derived k a,.perfect r b) ∈ derive t i ↔
      Selected t i (.derived k a) ∧ t.mood = .perfect ∧
      (t.recital = .speech ∨ t.recital = .brahmana) ∧
      r = .periphrastic ⟨k,[.localAffix a]⟩ false none ∧
      (b = .kr ∨ b = .bhu ∨ b = .asti) := by
  rw [derive_iff]
  have last : FinalSanadi ⟨k,[.localAffix a]⟩ := ⟨[],a,rfl⟩
  simp only [Continuation,Continues,Construction,Result.perfect.injEq,
    reduceCtorEq,and_false,exists_false,or_false]
  simp [Route,know,sound,plainRoot,last,and_assoc]
  intro _ _ _
  exact and_comm

/-- No immediate lexical grant of 41 survives a further attachment.
In particular an inner vid of knowing cannot supply vidām here. -/
theorem derived_imperative (t : Aim) (i : Source) (k : String) (a : Affix)
    (z : Result) (h : t.mood = .imperative) :
    (.derived k a,z) ∈ derive t i ↔
      Selected t i (.derived k a) ∧ z = .deferred ⟨k,[.localAffix a]⟩ := by
  simp [derive_iff,Continuation,Continues,Construction,Route,Command,know,plainRoot,h]

theorem movement (t : Aim) (k : String) (x : ClassMarkers.Intensive)
    (r : PerfectRoute) (b : PerfectAux.Bearer) (hm : x.motion = true) :
    (.derived k .yan,.perfect r b) ∈ derive t (.intensive k x) ↔
      x.sense = .crookedMotion ∧ t.mood = .perfect ∧
      (t.recital = .speech ∨ t.recital = .brahmana) ∧
      r = .periphrastic ⟨k,[.localAffix .yan]⟩ false none ∧
      (b = .kr ∨ b = .bhu ∨ b = .asti) := by
  rw [derived_perfect]
  apply and_congr_left
  intro _
  simp [Selected,Intensive,hm,or_and_right,exists_or,readStep,and_assoc]

/-! Controls use the lexical contrasts of the two local modules.
The lists of bearers are predictions at the marked stage. -/

private def report : Aim := ⟨.perfect,⟨.parasmai,.third,.sg⟩,.speech⟩
private def command : Aim := ⟨.imperative,⟨.parasmai,.second,.du⟩,.speech⟩

private def trio (k : String) (a : Affix) : List (Base × Result) :=
  let am := PerfectRoute.periphrastic ⟨k,[.localAffix a]⟩ false none
  [(.derived k a,.perfect am .kr),(.derived k a,.perfect am .bhu),
   (.derived k a,.perfect am .asti)]

private def wish : Context := {word := "putra",agent := 4,beneficiary := 4}
private def comparison : Context :=
  {word := "payas",relation := .agent,predicate := .actLike,standard := some 0}

example :
    derive report (.comparison wish) =
      [(.phrase,.paraphrase)] ++ trio "putra" .kyac ++ trio "putra" .kamyac ∧
    derive report (.comparison {wish with beneficiary := 2}) = [] ∧
    derive report (.comparison comparison) =
      [(.phrase,.paraphrase)] ++ trio "paya" .kyan ++ trio "payas" .kyan ∧
    derive report (.comparison {comparison with word := "ojas"}) =
      [(.phrase,.paraphrase)] ++ trio "oja" .kyan := by decide

example :
    derive report (.action {word := "kaṣṭa",action := .crookedEffort,role := .dative}) =
      [(.phrase,.paraphrase)] ++ trio "kaṣṭa" .kyan ∧
    derive report (.action {word := "kaṣṭa",action := .crookedEffort}) = [] ∧
    derive report (.action {word := "megha",action := .make}) =
      [(.phrase,.paraphrase)] ++ trio "megha" .kyan ∧
    derive report (.action {word := "namas",action := .worship}) =
      [(.phrase,.paraphrase)] ++ trio "namas" .kyac ∧
    derive report (.action {word := "cīvara",action := .wear}) =
      [(.phrase,.paraphrase)] ++ trio "cīvara" .nin := by decide

private def stride (s : ClassMarkers.Sense) : Source :=
  .intensive "kram" ⟨[.consonant "k",.consonant "r",.vowel "a",.consonant "m"],true,s⟩

example :
    derive report (stride .repeated) = [(.phrase,.paraphrase)] ∧
    derive report (stride .crookedIntent) = [] ∧
    derive report (stride .crookedMotion) = trio "kram" .yan ∧
    derive {report with recital := .mantra} (stride .crookedMotion) =
      [(.derived "kram" .yan,.deferred ⟨"kram",[.localAffix .yan]⟩)] := by decide

example :
    derive report (.extend .panRetroflex .praise) =
      trio "paṇ" .aya ++ [(.plain "paṇ",.deferred (plainRoot "paṇ"))] ∧
    derive report (.extend .panRetroflex .commerce) = [] ∧
    derive report (.extend .rt .aversion) =
      trio "ṛt" .iyan ++ [(.plain "ṛt",.deferred (plainRoot "ṛt"))] ∧
    derive command (.extend .rt .aversion) =
      [(.derived "ṛt" .iyan,.deferred ⟨"ṛt",[.localAffix .iyan]⟩)] := by decide

example :
    derive command (.primary "vid.know") =
      [(.plain "vid.know",.imperative know (.direct ⟨"loṭ",.addressee,.two⟩)),
       (.plain "vid.know",.imperative know
         (.complex "vidām" none "kṛñ" ⟨"loṭ",.addressee,.two⟩))] ∧
    derive report (.primary "vid.know") =
      [(.plain "vid.know",.perfect (.ordinary know) .main),
       (.plain "vid.know",.perfect (.periphrastic know true none) .kr),
       (.plain "vid.know",.perfect (.periphrastic know true none) .bhu),
       (.plain "vid.know",.perfect (.periphrastic know true none) .asti)] ∧
    onward command (.derived "vid.know" .yan) =
      [.deferred ⟨"vid.know",[.localAffix .yan]⟩] := by decide

end Panini.Whole.ExtendedBase
