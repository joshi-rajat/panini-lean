import Panini.Whole.Pass
import Panini.Whole.Agreement
import Panini.Certified.Tense
import Panini.Certified.Retention
import Panini.Certified.StemElisions
import Panini.Certified.VerbAlternation

/-!
# The two answers to a tense-selection problem about going

One unprefixed, ordinary agentive parasmaipada gam in bhāṣā. We cover
prathama singular and dual in the parokṣa, non-today past. The question
must concern this event, and every temporal alternative must qualify.
The speaker's perception and the contextual lower bound for recency are
supplied. A linked ha or śaśvat can independently restore laṅ. Two
grounds together still give one laṅ. No recollection, sma, purā, reply,
denial or other special construction. A directly apprehended event lies
outside this fragment, even when another derivation licenses laṅ.

Unlike the left-edge calculation in PastContext or the two voices of
hve in CallingBase, the choice here controls the fate of tip or tas
and the penultimate vowel of the perfect. We take prepared agaccha-
(including the past augment and class sign) and ja + gam (including
copy preparation) as lexical inputs. The form is returned in IAST
before word-final changes, accent or external sandhi. In particular
jagmatus precedes the resolution of s at pause.

Kāśikā on the two past alternatives, with Nyāsa on the time of the
event asked about, and the gam examples in 117 and 6.4.98.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.115.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.116.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.117.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.98.htm
Ending substitutions, kit from the non-pit position, and ṇit lengthening.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.82.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.100.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.101.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.5.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.116.htm
-/

namespace Panini.Whole.NearPast
open Batch Grammar Certified

structure Input where
  event : Nat
  time : Tense.Calendar
  actor : Personal.Party
  associate : Option B018.Associate := none
  seen : List Nat := []
  questions : List Nat := []
  ha : List Nat := []
  shashvat : List Nat := []

inductive Past where | imperfect | perfect
  deriving DecidableEq

inductive Count where | one | two
  deriving DecidableEq

structure Frame where
  tense : Past
  n : Count
  deriving DecidableEq

def scene (x : Input) (s : Tense.Sign) : Tense.Scene :=
  {time := x.time, root := .other 982, result := .give s, event := x.event,
   perceptions := x.seen, questions := x.questions,
   words := x.ha.map (·, .ha) ++ x.shashvat.map (·, .shashvat)}

def Unseen (x : Input) := x.event ∉ x.seen ∧ Tense.Earlier x.time

def Additional (x : Input) :=
  (x.event ∈ x.questions ∧ Tense.Near x.time) ∨ x.event ∈ x.ha ∨ x.event ∈ x.shashvat

def alternatives (x : Input) : List Past :=
  if Tense.perfect (scene x .lit) then
    if Tense.nearQuery (scene x .lan) || Tense.history (scene x .lan) then
      [.imperfect,.perfect]
    else [.perfect]
  else []

theorem alternatives_iff (x : Input) (t : Past) :
    t ∈ alternatives x ↔ Unseen x ∧ (t = .perfect ∨ Additional x) := by
  have a : Tense.perfect (scene x .lit) = true ↔ Unseen x := by
    rw [Tense.exactPerfect.iff_spec]
    exact and_iff_left rfl
  have b : (Tense.nearQuery (scene x .lan) || Tense.history (scene x .lan)) = true ↔
      Additional x ∧ Unseen x := by
    rw [Bool.or_eq_true,Tense.exactNearQuestion.iff_spec,Tense.exactHistory.iff_spec]
    simp [Tense.QuestionLaw,Tense.HistoryLaw,Tense.BothPasts,Tense.Indirect,
      Tense.Word,scene,Additional,Unseen,or_and_right,and_assoc]
  unfold alternatives
  by_cases u : Unseen x <;> by_cases v : Additional x <;> cases t <;>
    simp [a,b,u,v]

def Count.v : Count → B018.Vacana
  | .one => .eka
  | .two => .dvi

def Count.raw (n : Count) := Agreement.make .parasmai .prathama n.v

def decode : Personal.Agreement → Option Count
  | ⟨.prathama,.eka⟩ => some .one
  | ⟨.prathama,.dvi⟩ => some .two
  | _ => none

def select (x : Input) := (Personal.controller x.actor x.associate).bind decode

def Controls (x : Input) (n : Count) :=
  Agreement.CertifiedChoice x.actor x.associate .parasmai n.raw

theorem select_iff (x : Input) (n : Count) : select x = some n ↔ Controls x n := by
  have d (a : Personal.Agreement) : decode a = some n ↔ a = ⟨.prathama,n.v⟩ := by
    rcases a with ⟨p,k⟩
    cases n <;> cases p <;> cases k <;> decide
  have a : n.raw = Agreement.make .parasmai n.raw.person n.raw.number := rfl
  rw [Controls,Agreement.controls,and_iff_left a]
  change select x = some n ↔ Personal.controller x.actor x.associate = some ⟨.prathama,n.v⟩
  unfold select
  cases Personal.controller x.actor x.associate <;> simp [d]

theorem controls_iff (x : Input) (n : Count) :
    Controls x n ↔ .prathama = B018.agree x.actor.id x.associate ∧
      Personal.CountFits x.actor.count n.v := by
  have a : n.raw = Agreement.make .parasmai n.raw.person n.raw.number := rfl
  rw [Controls,Agreement.controls,and_iff_left a,Personal.controller_iff]
  rfl

def Domain (x : Input) := Unseen x ∧ .prathama = B018.agree x.actor.id x.associate ∧
  (x.actor.count = 1 ∨ x.actor.count = 2)

def start : Pass Input Agreement.Ending Frame where
  accepts := Domain
  allows x e f := Controls x f.n ∧ e = f.n.raw ∧ Unseen x ∧
    (f.tense = .perfect ∨ Additional x)
  run x := (select x).toList.flatMap fun n =>
    (alternatives x).map fun t => (n.raw,⟨t,n⟩)
  checked := by
    rintro x e ⟨t,n⟩
    simp only [List.mem_flatMap,Option.mem_toList,List.mem_map,alternatives_iff,
      Prod.mk.injEq,Frame.mk.injEq]
    constructor
    · rintro ⟨_,c,_,⟨u,a⟩,rfl,rfl,rfl⟩
      exact ⟨(select_iff _ _).mp c,rfl,u,a⟩
    · rintro ⟨c,rfl,u,a⟩
      exact ⟨n,(select_iff _ _).mpr c,t,⟨u,a⟩,rfl,rfl,rfl⟩
  progress := by
    intro x
    constructor
    · rintro ⟨u,p,h|h⟩
      · exact ⟨Count.one.raw,⟨.perfect,.one⟩,(controls_iff _ _).mpr ⟨p,h⟩,rfl,u,.inl rfl⟩
      · exact ⟨Count.two.raw,⟨.perfect,.two⟩,(controls_iff _ _).mpr ⟨p,h⟩,rfl,u,.inl rfl⟩
    · rintro ⟨_,⟨t,n⟩,h,_,u,_⟩
      obtain ⟨p,k⟩ := (controls_iff _ n).mp h
      exact ⟨u,p,by cases n <;> first | exact Or.inl k | exact Or.inr k⟩

def Frame.cell (f : Frame) : AgreementEndings.Cell :=
  ⟨match f.tense with | .imperfect => .lang | .perfect => .lit,
   .para,.prathama,Personal.number62 f.n.v⟩

def Frame.changed (f : Frame) := B061.perfectActive f.cell.slot
def Frame.secondary (f : Frame) := B062.secondary f.cell.pada f.cell.person f.cell.number
def Frame.pending (f : Frame) : AgreementEndings.Pending :=
  ⟨f.cell.mode,.original ⟨.parasmai,.third,match f.n with | .one => .sg | .two => .du⟩⟩

def validates (f : Frame) :=
  AgreementEndings.test AgreementEndings.assign ⟨f.cell,f.n.raw.citation⟩ &&
  match f.tense,f.n with
  | .perfect,_ => AgreementEndings.test AgreementEndings.perfect ⟨f.cell,f.changed.citation⟩
  | .imperfect,.one => AgreementEndings.test AgreementEndings.loseI ⟨f.pending,f.secondary⟩
  | .imperfect,.two => AgreementEndings.sharedRun .four ⟨f.cell,f.secondary⟩

def Licensed (f : Frame) :=
  AgreementEndings.assignment ⟨f.cell,f.n.raw.citation⟩ ∧
  match f.tense,f.n with
  | .perfect,_ => AgreementEndings.perfectSpec ⟨f.cell,f.changed.citation⟩
  | .imperfect,.one => AgreementEndings.loseISpec ⟨f.pending,f.secondary⟩
  | .imperfect,.two => AgreementEndings.sharedSpec .four ⟨f.cell,f.secondary⟩

theorem validates_iff (f : Frame) : validates f = true ↔ Licensed f := by
  rcases f with ⟨t,n⟩
  cases t <;> cases n <;>
    simp only [validates,Licensed,Bool.and_eq_true,AgreementEndings.exactTing.iff_spec,
      AgreementEndings.exactPerfectActive.iff_spec,AgreementEndings.exactSecondaryI.iff_spec,
      AgreementEndings.exactSecondaryFour.iff_spec]

theorem licensed (f : Frame) : Licensed f := by
  apply (validates_iff _).mp
  rcases f with ⟨t,n⟩
  cases t <;> cases n <;> rfl

/-- The p of the original tip and the ṇ of its replacement are independent. -/
def transfer (n : Count) : Retention.Request :=
  let c := (Frame.mk .perfect n).cell
  {left := [some ⟨.gam,.g,[.a,.m],.other⟩],suffix := .lit,
   front := .ordinary .a, result := .asK,
   markers := if (B061.basic c.row c.slot).pit then [.p] else []}

def elision (n : Count) : StemElisions.Penult :=
  let e := (Frame.mk .perfect n).changed
  {verb := .gam,left := "jag".toList,middle := 'a',last := 'm',
   following :=
     {sounds := e.text.toList,tense := .lit,
      marks := if Retention.perfect (transfer n) then ['k'] else []},
   out := "jagm".toList}

def lengthening (n : Count) : VerbAlternation.Site :=
  let e := (Frame.mk .perfect n).changed
  {left := "jag".toList,trial := 'a',right := ['m'],abhyasta := true,
   a :=
     {cls := .ardha,text := e.text.toList,tin := true,
      marks := if e.leftIt == "ṇ" then [.nn] else []},
   out := "jagAm".toList}

theorem transfer_iff (n : Count) :
    Retention.perfect (transfer n) = true ↔ n = .two := by
  rw [Retention.exactPerfect.iff_spec,Retention.perfectSpec]
  have ok : Retention.After (transfer n) (fun r => ¬ Retention.FinalCluster r.tokens) := by
    exact ((Retention.exactPerfect.iff_spec (transfer .two)).mp rfl).1
  rw [and_iff_right ok]
  cases n <;> decide

-- connects: Panini.Certified.Retention | Panini.Certified.StemElisions | loss_iff | In the perfect of gam only the dual inherits kit, allowing deletion before the actual vowel-initial replacement.
theorem loss_iff (n : Count) : StemElisions.five (elision n) = true ↔ n = .two := by
  rw [StemElisions.exactFive.iff_spec,StemElisions.Five]
  have vowel : StemElisions.Vowel (elision n).following := by
    cases n
    · exact ⟨'a',[],rfl,by decide⟩
    · exact ⟨'a',"tus".toList,rfl,by decide⟩
  have marked : StemElisions.Marked (elision n).following ↔ n = .two := by
    simp [StemElisions.Marked,elision,transfer_iff]
  constructor
  · exact fun h => marked.mp h.2.2.2.1
  · have ordinary : (elision n).following.tag ≠ .ang := by
      change StemElisions.AffixId.other ≠ .ang
      decide
    exact fun h => ⟨vowel,ordinary,.inl rfl,marked.mpr h,rfl⟩

theorem length_iff (n : Count) :
    VerbAlternation.penultRun (lengthening n) = true ↔ n = .one := by
  rw [VerbAlternation.exactPenult.iff_spec,VerbAlternation.Penult]
  rw [and_iff_left ⟨rfl,'m',rfl,rfl⟩]
  cases n <;> unfold VerbAlternation.Marked <;> decide

def perfectStem (n : Count) :=
  if StemElisions.five (elision n) then String.mk (elision n).out
  else if VerbAlternation.penultRun (lengthening n) then
    String.mk ((lengthening n).out.map fun c => if c = 'A' then 'ā' else c)
  else "jagam"

structure Shape where
  replacement : String
  stem : String
  ending : String
  deriving DecidableEq

def Shape.word (s : Shape) := s.stem ++ s.ending

def realize (f : Frame) : Shape :=
  match f.tense with
  | .perfect => ⟨f.changed.citation,perfectStem f.n,f.changed.text⟩
  | .imperfect =>
    let e := AgreementEndings.spell f.secondary
    ⟨e,"agaccha",e⟩

def expected : Frame → Shape
  | ⟨.perfect,.one⟩ => ⟨"ṇal","jagām","a"⟩
  | ⟨.perfect,.two⟩ => ⟨"atus","jagm","atus"⟩
  | ⟨.imperfect,.one⟩ => ⟨"t","agaccha","t"⟩
  | ⟨.imperfect,.two⟩ => ⟨"tām","agaccha","tām"⟩

-- connects: Panini.Certified.AgreementEndings | Panini.Certified.VerbAlternation | resolved | The replacement selected for the singular perfect feeds ṇit lengthening, unlike either imperfect or the kit dual.
theorem resolved (f : Frame) : Licensed f ∧ realize f = expected f := by
  refine ⟨licensed f,?_⟩
  rcases f with ⟨t,n⟩
  cases t with
  | imperfect => cases n <;> rfl
  | perfect =>
    cases n <;> simp only [realize,perfectStem,loss_iff,length_iff,
      reduceCtorEq,if_true,if_false] <;> rfl

def finish : Pass Frame Shape String where
  accepts _ := True
  allows f s w := Licensed f ∧ s = expected f ∧ w = s.word
  run f := if validates f then [(realize f,(realize f).word)] else []
  checked := by
    intro f s w
    simp only [validates_iff,(resolved f).1,(resolved f).2,if_true,List.mem_singleton,
      Prod.mk.injEq,true_and]
    constructor <;> rintro ⟨rfl,rfl⟩ <;> exact ⟨rfl,rfl⟩
  progress := fun f => iff_of_true trivial ⟨expected f,_,licensed f,rfl,rfl⟩

def grammar := start.chain finish (fun _ _ _ _ => trivial)

theorem path_iff (x : Input) (e : Agreement.Ending) (f : Frame) (s : Shape) (w : String) :
    ((e,f,s),w) ∈ grammar.run x ↔
      (Controls x f.n ∧ e = f.n.raw ∧ Unseen x ∧ (f.tense = .perfect ∨ Additional x)) ∧
      Licensed f ∧ s = expected f ∧ w = s.word :=
  grammar.checked x (e,f,s) w

-- connects: Panini.Certified.Tense | Panini.Certified.AgreementEndings | surface_iff | Recency attaches to the event in question. The extra laṅ option survives as t or tām, while liṭ produces jagāma or jagmatus.
theorem surface_iff (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔
    Unseen x ∧ .prathama = B018.agree x.actor.id x.associate ∧
      ((x.actor.count = 1 ∧ (w = "jagāma" ∨ (Additional x ∧ w = "agacchat"))) ∨
       (x.actor.count = 2 ∧ (w = "jagmatus" ∨ (Additional x ∧ w = "agacchatām")))) := by
  have h : w ∈ grammar.outputs x ↔ ∃ f : Frame, Controls x f.n ∧ Unseen x ∧
      (f.tense = .perfect ∨ Additional x) ∧ w = (expected f).word := by
    rw [Pass.realizes]
    constructor
    · rintro ⟨⟨e,f,s⟩,⟨c,_,u,a⟩,_,k,h⟩
      exact ⟨f,c,u,a,h.trans (congrArg Shape.word k)⟩
    · rintro ⟨f,c,u,a,rfl⟩
      exact ⟨(f.n.raw,f,expected f),⟨c,rfl,u,a⟩,licensed f,rfl,rfl⟩
  rw [h]
  constructor
  · rintro ⟨⟨t,n⟩,c,u,a,rfl⟩
    obtain ⟨p,k⟩ := (controls_iff _ n).mp c
    refine ⟨u,p,?_⟩
    cases t <;> cases n
    · exact .inl ⟨k,.inr ⟨a.resolve_left (by decide),rfl⟩⟩
    · exact .inr ⟨k,.inr ⟨a.resolve_left (by decide),rfl⟩⟩
    · exact .inl ⟨k,.inl rfl⟩
    · exact .inr ⟨k,.inl rfl⟩
  · rintro ⟨u,p,(⟨k,rfl|⟨a,rfl⟩⟩|⟨k,rfl|⟨a,rfl⟩⟩)⟩
    · exact ⟨⟨.perfect,.one⟩,(controls_iff _ _).mpr ⟨p,k⟩,u,.inl rfl,rfl⟩
    · exact ⟨⟨.imperfect,.one⟩,(controls_iff _ _).mpr ⟨p,k⟩,u,.inr a,rfl⟩
    · exact ⟨⟨.perfect,.two⟩,(controls_iff _ _).mpr ⟨p,k⟩,u,.inl rfl,rfl⟩
    · exact ⟨⟨.imperfect,.two⟩,(controls_iff _ _).mpr ⟨p,k⟩,u,.inr a,rfl⟩

theorem progress (x : Input) : Domain x ↔ grammar.run x ≠ [] := grammar.productive x

theorem witness (x : Input) (h : Domain x) :
    (if x.actor.count = 1 then "jagāma" else "jagmatus") ∈ grammar.outputs x := by
  rw [surface_iff]
  obtain ⟨u,p,k|k⟩ := h
  · exact ⟨u,p,.inl ⟨k,.inl (by simp [k])⟩⟩
  · exact ⟨u,p,.inr ⟨k,.inl (by simp [k])⟩⟩

/-- The only unbounded work consists of structural traversals of the input
lists. There is at most one controller, two tenses and one continuation each. -/
theorem bounded (x : Input) : (grammar.run x).length ≤ 2 := by
  have step (l : List (Agreement.Ending × Frame)) :
      (l.flatMap fun (e,f) => (finish.run f).map fun (s,w) => ((e,f,s),w)).length =
      l.length := by
    induction l with
    | nil => rfl
    | cons head tail ih =>
      rcases head with ⟨e,f⟩
      rw [List.flatMap_cons,List.length_append,List.length_map,ih]
      have single : (finish.run f).length = 1 := by simp [finish,validates_iff,licensed]
      rw [single,List.length_cons,Nat.add_comm]
  change ((start.run x).flatMap fun (e,f) =>
    (finish.run f).map fun (s,w) => ((e,f,s),w)).length ≤ 2
  rw [step]
  simp only [start,alternatives]
  cases select x <;> cases Tense.perfect (scene x .lit) <;>
    cases Tense.nearQuery (scene x .lan) <;> cases Tense.history (scene x .lan) <;> simp

def asked : Input :=
  {event := 7,time := ⟨40,30,20,⟨20,some 3⟩,[]⟩,actor := ⟨2,1⟩,questions := [7]}

theorem examples :
    grammar.outputs asked = ["agacchat","jagāma"] ∧
    grammar.outputs {asked with actor := ⟨2,2⟩} = ["agacchatām","jagmatus"] ∧
    grammar.outputs {asked with questions := [],ha := [7]} = ["agacchat","jagāma"] ∧
    grammar.outputs {asked with shashvat := [7]} = ["agacchat","jagāma"] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem controls :
    grammar.outputs {asked with questions := [6]} = ["jagāma"] ∧
    grammar.outputs {asked with time := {asked.time with recent := 21}} = ["jagāma"] ∧
    grammar.outputs {asked with time := {asked.time with more := [⟨17,some 1⟩]}} =
      ["jagāma"] ∧
    grammar.outputs {asked with seen := [7]} = [] ∧
    grammar.outputs {asked with time := {asked.time with more := [⟨30,some 2⟩]}} = [] ∧
    grammar.outputs {asked with actor := ⟨2,3⟩} = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.NearPast
