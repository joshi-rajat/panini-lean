import Panini.Whole.Agreement
import Panini.Whole.CopyStem
import Panini.Whole.FinalLoss
import Panini.Certified.Tense
import Panini.Certified.Retention
import Panini.Certified.RootReplacements
import Panini.Certified.RootGrades
import Panini.Certified.StemLength
import Panini.Certified.StemChanges
import Panini.Certified.VerbAlternation

/-!
# Two sources of ji, one reduplicated spelling, two perfect stems

Ordinary unprefixed agentive parasmaipada of ji jaye and jyā vayohānau,
third person with ordinary cardinal agreement, dual and plural only.
The caller resolves the lexical entry and the event's time readings and
supplies the perceived event identifiers. No competing narrative particles,
questions, special uses of liṭ, periphrasis, derived bases, additional
voice grounds, accent, optional consonant doubling or external sandhi.
The basic pause spelling is used.

PerfectBase's grah group omits jyā. PerfectGrade stops before the copy
and treats liquid finals. The contrast here is *within* one spelling
of the entire doubled base, outside the ciñ alternatives of PerfectPast.
The test for 7.3.57 must survive the contraction which destroys the
surface difference between the two roots.

Kāśikā on the ordinary indirect past, replacement series and inherited
apit condition. In particular the cluster test is at the end of the root.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.115.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.82.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.5.htm

Kāśikā and Nyāsa at 7.3.57 expressly distinguish derived ji and give
jijyatuḥ and jijyuḥ, with atus, us and yaṇ. The lexical ji forms
jigyatuḥ and jigyuḥ are also listed in A Guide to Sanskrit Verbs,
printed p. 65, under ji “to conquer”, perfect, third person. Event records below are
illustrative predictions. Follow the Nyāsa's test of kutva on the
contracted root. We check that prior lengthening under 6.4.2 would
not alter either the lexical test or the later yaṇ.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.57.htm
* https://www.ebharatisampat.in/pdfs/ebharati-pdf-1617860011A-guide-to-sanskrit-verbs-kriya-pada-prakasa-1886.pdf#page=86
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.16.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.2.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.82.htm
-/

namespace Panini.Whole.PalatalGrade

open Batch Certified Grammar
open RootGrades (Head Repetition)
open B123 (Block)
abbrev Text := List Char

inductive Root where | conquer | age
  deriving DecidableEq
inductive Column where | dual | plural
  deriving DecidableEq

structure Input where
  root : Root
  time : Tense.Calendar
  event : Nat
  count : Nat
  seen : List Nat := []

def report (x : Input) : Tense.Scene :=
  { time := x.time, event := x.event, perceptions := x.seen, result := .give .lit,
    root := .other (match x.root with | .conquer => 561 | .age => 1499) }

def Column.number : Column → B018.Vacana
  | .dual => .dvi | .plural => .bahu

def counted (x : Input) (n : Column) :=
  Agreement.counted x.count .parasmai (Agreement.make .parasmai .prathama n.number)

def select (x : Input) : Option Column :=
  if Tense.perfect (report x) then
    if counted x .dual then some .dual
    else if counted x .plural then some .plural else none
  else none

def Fits (x : Input) (n : Column) :=
  x.event ∉ x.seen ∧ Tense.Earlier x.time ∧ Personal.CountFits x.count n.number

def Domain (x : Input) := x.event ∉ x.seen ∧ Tense.Earlier x.time ∧ 2 ≤ x.count

-- connects: Panini.Certified.Tense | Panini.Whole.Agreement | select_iff | Perception of this event and its time constrain liṭ, and the counted active triplet determines the surviving weak column.
theorem select_iff (x : Input) (n : Column) : select x = some n ↔ Fits x n := by
  have time : Tense.perfect (report x) = true ↔ x.event ∉ x.seen ∧ Tense.Earlier x.time := by
    rw [Tense.exactPerfect.iff_spec]
    exact and_iff_left rfl
  have d : counted x .dual = true ↔ x.count = 2 := Agreement.count_iff ..
  have p : counted x .plural = true ↔ 3 ≤ x.count := Agreement.count_iff ..
  by_cases h : x.count = 2
  · have z : ¬3 ≤ x.count := by omega
    cases n <;> simp [select,time,d,p,Fits,Column.number,Personal.CountFits,h,z]
  · cases n <;> simp [select,time,d,p,Fits,Column.number,Personal.CountFits,h,and_assoc]

theorem licensed (x : Input) : Domain x ↔ ∃ n, Fits x n := by
  constructor
  · rintro ⟨h,t,k⟩
    by_cases d : x.count = 2
    · exact ⟨.dual,h,t,d⟩
    · exact ⟨.plural,h,t,show 3 ≤ x.count by omega⟩
  · rintro ⟨n,h,t,k⟩
    refine ⟨h,t,?_⟩
    cases n <;> simp [Column.number,Personal.CountFits] at k <;> omega

def cell (n : Column) : AgreementEndings.Cell :=
  ⟨.lit,.para,.prathama,Personal.number62 n.number⟩

def replacement (n : Column) := B061.perfectActive (cell n).slot

def admits (n : Column) :=
  AgreementEndings.test AgreementEndings.perfect ⟨cell n,(replacement n).citation⟩

def ending : Column → Text
  | .dual => ['a','t','u','s']
  | .plural => ['u','s']

theorem endings (n : Column) : admits n = true ∧ (replacement n).text.toList = ending n := by
  refine ⟨(AgreementEndings.exactPerfectActive.iff_spec _).mpr
    ⟨rfl,rfl,AgreementEndings.activeIndex _ rfl⟩,?_⟩
  cases n <;> rfl

def shape : Root → Retention.Root
  | .conquer => ⟨.other,.j,[.i],.other⟩
  | .age => ⟨.other,.j,[.y,.a],.other⟩

def marking (r : Root) (n : Column) : Retention.Request :=
  {left := [some (shape r)],suffix := .lit, result := .asK,
   markers := if (B061.basic (cell n).row (cell n).slot).pit then [.p] else [],
   front := .ordinary (if (replacement n).text.toList.head? == some 'a' then .a else .u)}

def weak (r : Root) (n : Column) := admits n && Retention.perfect (marking r n)

-- connects: Panini.Certified.AgreementEndings | Panini.Certified.Retention | weak_grant | The ending offered at the counted slot inherits absence of p from tas or jhi, even with initial jy in the root.
theorem weak_grant (r : Root) (n : Column) : weak r n = true := by
  rw [weak,(endings n).1,Bool.true_and,Retention.exactPerfect.iff_spec]
  refine ⟨⟨[],shape r,rfl,?_⟩,rfl,?_,rfl⟩
  · rintro ⟨pre,penult,final,e,_,c⟩
    have last : (shape r).tokens.getLast? = some final := by rw [e]; simp
    apply c
    cases r <;> simp [shape,Retention.Root.tokens] at last <;>
      subst final <;> decide
  · cases n <;> change Sound.p ∉ ([] : List Sound) <;> simp

/-! A successful contraction supplies both the copying host and its
history. The lexical index alone does not make jyā into a second ji. -/

def ji : Block := ⟨[.j],.i,[]⟩
def original : Root → Block
  | .conquer => ji | .age => B123.jyaa

def trial (r : Root) (k : Bool) : RootReplacements.Site :=
  ⟨{root := match r with | .conquer => .other | .age => .jya,
    suffix := .lit, it := if k then [.k] else []},B123.vocalise (original r)⟩

def contracts (r : Root) (k : Bool) :=
  RootReplacements.applyRoot .second RootReplacements.secondTrigger (trial r k)

open RootReplacements in
theorem contracts_iff (r : Root) (k : Bool) :
    contracts r k = true ↔ r = .age ∧ k = true := by
  rw [contracts,exactSecond.iff_spec]
  cases r <;> cases k <;>
    simp [SecondLaw,Result,trial,reading,original] <;> rfl

structure Host where
  origin : Head
  block : Block
  deriving DecidableEq

def prepare (r : Root) (n : Column) : Host :=
  let k := weak r n
  if contracts r k then ⟨.fromJya,(trial r k).out⟩
  else ⟨if r == .conquer then .jiConquer else .other 'j',original r⟩

def owner : Root → Head
  | .conquer => .jiConquer | .age => .fromJya

-- connects: Panini.Certified.Retention | Panini.Certified.RootReplacements | prepare_eq | The inferred kit makes jyā contract, producing exactly the host of ji but preserving its distinct derivational source.
theorem prepare_eq (r : Root) (n : Column) : prepare r n = ⟨owner r,ji⟩ := by
  simp only [prepare,weak_grant,contracts_iff,and_true]
  cases r <;> rfl

def ctx : CopyStem.Context := {outside := .lit}
abbrev History := CopyStem.Trace × B126.Form

def histories (r : Root) (n : Column) :=
  CopyStem.pipeline.run (ctx,.root 0 (.one (prepare r n).block))

def common : History := CopyStem.witness ctx (.one ji)

theorem same_copy (r : Root) (n : Column) : histories r n = [common] := by
  rw [histories,prepare_eq]
  exact CopyStem.progress ctx 0 (.one ji) (.inr ⟨rfl,.inl (.inl rfl)⟩)

def slp (w : B126.Form) : Text :=
  w.map fun c => Integration.Strong.slp (Phonemes.from126 c)

def prior (h : History) := slp h.1.2.2.2
def right (h : History) := slp (CopyStem.render h.1.2.1.raw.second.text)

def cause (h : History) : Repetition :=
  if (prior h).isEmpty then .none
  else match h.1.2.1.why with
    | .lit => .own .lit
    | .san => .own .san
    | _ => .own .other

def initial (b : Head) (history : Repetition) (c v : Char) : RootGrades.Initial :=
  ⟨b,history,[v],[],[B173.velar c,v]⟩

def revise (b : Head) (history : Repetition) (c v : Char) :=
  if RootGrades.jiRun (initial b history c v) then B173.velar c else c

def onset : Root → Char
  | .conquer => 'g' | .age => 'j'

theorem change_iff (r : Root) (rep : Repetition) (v : Char) :
    RootGrades.jiRun (initial (owner r) rep 'j' v) = true ↔
      r = .conquer ∧ (rep = .own .san ∨ rep = .own .lit) := by
  rw [RootGrades.exactJi.iff_spec]
  cases r <;> simp [RootGrades.Ji,initial,owner,B173.velar]

-- connects: Panini.Whole.CopyStem | Panini.Certified.RootGrades | lexical_split | Even with identical doubled text and short copies, only lexical ji can change the second initial. The vowel quantity cannot change that decision.
theorem lexical_split (r : Root) (n : Column) (h : History) (ok : h ∈ histories r n) (v : Char) :
    slp h.2 = "jiji".toList ∧ prior h = ['j','i'] ∧ right h = ['j','i'] ∧
    revise (prepare r n).origin (cause h) 'j' v = onset r := by
  rw [same_copy,List.mem_singleton] at ok
  subst h
  refine ⟨rfl,rfl,rfl,?_⟩
  have k : cause common = .own .lit := rfl
  rw [prepare_eq,k,revise]
  simp only [change_iff,or_true,and_true]
  cases r <;> rfl

/-! A single kit assignment also blocks ordinary guṇa. Retain the
quantity computation separately, then compare both root-final choices
against the actual beginning of atus or us. -/

def trialGrade (xs : Text) (v : Char) (k : Bool) (s : Text) : VerbAlternation.Site :=
  ⟨xs,v,[],{cls := .ardha,text := s,marks := if k then [.k] else [],tin := true},
    xs ++ ['e'],false,true⟩

theorem no_grade (xs : Text) (v : Char) (r : Root) (n : Column) (s : Text) :
    VerbAlternation.regularRun (trialGrade xs v (weak r n) s) = false := by
  rw [← Bool.not_eq_true,VerbAlternation.exactRegular.iff_spec,weak_grant]
  exact fun h => h.1.2.1 (.head _)

def lengthSite (b : Head) (front : Text) (c v : Char) : StemLength.Vocalization :=
  ⟨⟨front ++ [c],v,[],front ++ [c,B151.lengthen v]⟩,
    if b == .fromJya then .fromY else .plain⟩

def quantity (b : Head) (front : Text) (c v : Char) :=
  if StemLength.vocalRun (lengthSite b front c v) then B151.lengthen v else v

theorem quantity_iff (r : Root) :
    StemLength.vocalRun (lengthSite (owner r) ['j','i'] (onset r) 'i') = true ↔
    r = .age := by
  rw [StemLength.exactVocal.iff_spec]
  cases r with
  | conquer =>
    refine ⟨?_,by intro e; cases e⟩
    rintro ⟨_,_,h,_⟩
    cases h with
    | inl h => cases h.1
    | inr h => cases h.1
  | age =>
    exact iff_of_true ⟨rfl,⟨['j','i'],'j',rfl,by unfold StemLength.Hal; decide⟩,.inl ⟨rfl,rfl⟩,
      ⟨'I',.inr (.inl ⟨rfl,rfl⟩),rfl⟩⟩ rfl

def suffix (s : Text) : StemChanges.Affix := {tag := .other,sounds := s}

def expand (xs : Text) (c v : Char) (s : Text) : StemChanges.Simple :=
  {left := xs ++ [c],last := v,following := suffix s,source := .root,
    out := xs ++ [c,'i','y']}

def glide (xs : Text) (c v : Char) (s : Text) : StemChanges.Many :=
  ⟨.root,.noMember,xs,[c],v,suffix s,false,xs ++ [c,'y']⟩

def join (xs : Text) (c v : Char) (s : Text) :=
  if StemChanges.manyY (glide xs c v s) then (glide xs c v s).out ++ s
  else if StemChanges.extended (expand xs c v s) then (expand xs c v s).out ++ s
  else xs ++ [c,v] ++ s

open StemChanges in
theorem priority (n : Column) (c v : Char) (hv : IClass v) :
    extended (expand ['j','i'] c v (ending n)) = true ∧
    manyY (glide ['j','i'] c v (ending n)) = true ∧
    join ['j','i'] c v (ending n) = ['j','i',c,'y'] ++ ending n := by
  have a : Begins (· ∈ vowels) (suffix (ending n)) := by
    cases n
    · exact ⟨'a',['t','u','s'],rfl,by decide⟩
    · exact ⟨'u',['s'],rfl,by decide⟩
  have b : ¬ InternalPair [c] := by
    rintro ⟨s,x,y,e,_⟩
    have len := congrArg List.length e
    simp at len
  have y : manyY (glide ['j','i'] c v (ending n)) = true := by
    apply (exactManyY.iff_spec _).mpr
    exact ⟨⟨.inl rfl,.inl rfl,⟨'i',by simp [glide],by decide⟩,b,a⟩,hv,rfl⟩
  refine ⟨(exactExtended.iff_spec _).mpr ⟨a,.inl ⟨.inl rfl,hv,rfl⟩⟩,y,?_⟩
  rw [join,if_pos y]
  rfl

structure Trace where
  number : Column
  copy : Text
  host : Text
  second : Char
  deriving DecidableEq

def finish (r : Root) (n : Column) (h : History) : Trace × String :=
  let b := (prepare r n).origin
  let xs := prior h
  let c := (right h).headD ' '
  let v := (right h).getLast?.getD ' '
  let z := revise b (cause h) c v
  let w := quantity b xs z v
  let s := (replacement n).text.toList
  let u := if VerbAlternation.regularRun (trialGrade (xs ++ [z]) w (weak r n) s)
    then xs ++ [z,'e'] ++ s else join xs z w s
  (⟨n,xs,right h,z⟩,FinalLoss.pause (String.mk u))

def path (r : Root) (n : Column) : Trace := ⟨n,['j','i'],['j','i'],onset r⟩

def beforePause (n : Column) (c : Char) := String.mk (['j','i',c,'y'] ++ ending n)

-- connects: Panini.Certified.RootGrades | Panini.Certified.StemChanges | finish_eq | The changed or preserved initial is still heard after the shared copy supplies the extra vowel for yaṇ over iyaṅ.
theorem finish_eq (r : Root) (n : Column) (h : History) (ok : h ∈ histories r n) :
    finish r n h = (path r n,FinalLoss.pause (beforePause n (onset r))) := by
  obtain ⟨_,a,b,c⟩ := lexical_split r n h ok 'i'
  have v : StemChanges.IClass (quantity (prepare r n).origin ['j','i'] (onset r) 'i') := by
    rw [prepare_eq,quantity]
    simp only [quantity_iff]
    cases r
    · exact .inl rfl
    · exact .inr rfl
  simp only [finish,a,b,List.headD_cons,List.getLast?_cons_cons,List.getLast?_singleton,
    Option.getD_some,c,(endings n).2,no_grade,Bool.false_eq_true,↓reduceIte,
    (priority n _ _ v).2.2,path,beforePause]

def run (x : Input) : List (Trace × String) :=
  (select x).toList.flatMap fun n =>
    if admits n then (histories x.root n).map (finish x.root n) else []

def Evidence (x : Input) (t : Trace) (w : String) :=
  Fits x t.number ∧ t.copy = ['j','i'] ∧ t.host = ['j','i'] ∧
    ((x.root = .conquer ∧ t.second = 'g') ∨ (x.root = .age ∧ t.second = 'j')) ∧
    FinalLoss.Paused (beforePause t.number t.second) w

theorem realized (x : Input) :
    run x = (select x).toList.map fun n =>
      (path x.root n,FinalLoss.pause (beforePause n (onset x.root))) := by
  cases e : select x with
  | none => simp [run,e]
  | some n =>
    have h : common ∈ histories x.root n := by rw [same_copy]; exact .head _
    simp [run,e,(endings n).1,same_copy,finish_eq _ _ _ h]

-- connects: Panini.Whole.CopyStem | Panini.Whole.FinalLoss | sound_complete | The initial reconstructed from a licensed doubling remains recoverable in the full pausal form, after the final s of the actual ending.
theorem sound_complete (x : Input) (t : Trace) (w : String) :
    (t,w) ∈ run x ↔ Evidence x t w := by
  rcases t with ⟨n,a,b,c⟩
  simp only [realized,List.mem_map,Option.mem_toList,Option.mem_def,Prod.mk.injEq,select_iff,
    Evidence,FinalLoss.pause_iff,path,Trace.mk.injEq]
  constructor
  · rintro ⟨k,h,⟨rfl,rfl,rfl,rfl⟩,rfl⟩
    refine ⟨h,rfl,rfl,?_,rfl⟩
    cases x.root <;> simp [onset]
  · rintro ⟨h,rfl,rfl,d,rfl⟩
    have hc : c = onset x.root := by
      rcases d with ⟨e,f⟩ | ⟨e,f⟩ <;> simp [e,f,onset]
    subst c
    exact ⟨n,h,⟨rfl,rfl,rfl,rfl⟩,rfl⟩

theorem progress (x : Input) (ok : Domain x) :
    ∃ n, run x = [(path x.root n,FinalLoss.pause (beforePause n (onset x.root)))] := by
  obtain ⟨n,h⟩ := (licensed x).mp ok
  exact ⟨n,by rw [realized,(select_iff _ _).mpr h]; rfl⟩

def grammar : Pass Input Trace String where
  accepts := Domain
  allows := Evidence
  run := run
  checked := sound_complete
  progress x := by
    constructor
    · intro h
      obtain ⟨n,k⟩ := progress x h
      exact ⟨_,_,(sound_complete ..).mp (by rw [k]; exact .head _)⟩
    · rintro ⟨t,_,h,_⟩
      exact (licensed x).mpr ⟨t.number,h⟩

/-- One finite calendar and perception check, two count tests at most,
one CopyStem call on the licensed branch and no iteration at the boundary. -/
theorem bounded (x : Input) : (run x).length ≤ 1 := by
  rw [realized]
  cases select x <;> simp

def word (r : Root) (n : Column) := FinalLoss.pause (beforePause n (onset r))

theorem distinguish (r q : Root) (n m : Column) :
    word r n = word q m ↔ r = q ∧ n = m := by
  cases r <;> cases q <;> cases n <;> cases m <;> decide

theorem recover (x : Input) (r : Root) (n : Column) :
    word r n ∈ grammar.outputs x ↔ x.root = r ∧ Fits x n := by
  change word r n ∈ (run x).map Prod.snd ↔ _
  simp only [realized,List.mem_map,Option.mem_toList,Prod.exists,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,⟨m,h,rfl,rfl⟩,e⟩
    obtain ⟨a,b⟩ := (distinguish _ _ _ _).mp e
    subst m
    exact ⟨a,(select_iff x n).mp h⟩
  · rintro ⟨h,f⟩
    subst r
    exact ⟨_,_,⟨n,(select_iff x n).mpr f,rfl,rfl⟩,rfl⟩

def exampleInput (r : Root) (count : Nat) : Input :=
  ⟨r,⟨40,30,20,⟨22,some 2⟩,[]⟩,5,count,[4,6]⟩

theorem contrast :
    grammar.outputs (exampleInput .conquer 2) = ["jigyatuḥ"] ∧
    grammar.outputs (exampleInput .age 2) = ["jijyatuḥ"] ∧
    grammar.outputs (exampleInput .conquer 3) = ["jigyuḥ"] ∧
    grammar.outputs (exampleInput .age 3) = ["jijyuḥ"] := ⟨rfl,rfl,rfl,rfl⟩

theorem controls :
    "jijyuḥ" ∉ grammar.outputs (exampleInput .conquer 3) ∧
    "jigyatuḥ" ∉ grammar.outputs (exampleInput .age 2) ∧
    "jigiyatuḥ" ∉ grammar.outputs (exampleInput .conquer 2) ∧
    run {exampleInput .conquer 2 with seen := [5]} = [] ∧
    run {exampleInput .age 3 with time := ⟨40,30,20,⟨31,some 1⟩,[]⟩} = [] ∧
    run (exampleInput .conquer 1) = [] ∧
    revise .jiConquer (.outer .lit) 'j' 'i' = 'j' ∧
    contracts .age false = false := by decide

end Panini.Whole.PalatalGrade
