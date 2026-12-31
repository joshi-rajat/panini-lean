import Panini.Whole.Hire
import Panini.Whole.BhujSuffix
import Panini.Certified.Coordination
import Panini.Certified.Nonfinite

/-!
# The instrument in 3.4.37–40, from event to paraphrase and compound

Kāśikā on [1.4.42](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/04/),
[2.3.1 and 18](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/03/),
[3.4.37–40 and 46](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/),
[2.2.19–21](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/).
The instrumental is an independently checkable paraphrase, as with tailena
and hastena. The compound starts from the same nominal stem before suP.
The optional compound series begins at 3.4.47. No free word is emitted as
an alternative gerund. The finite occurrence remains outside the compound.

Scope is one action and its independent agent in a simple control graph,
ordinary masculine or neuter short-a nouns with unchanged combining stems,
and unprefixed verbal bases. The semantic annotations, nominal references,
efficacy ranking, syntactic dependencies and main verb analysis are inputs.
The ranking is relative to this event and may have ties. The numeric index
distinguishes homonyms. The five lexical grades follow the examples in the
Kāśikā, as in Batch.B059. There is no claim here to derive the grades,
inflect the main verb, decide distinct-action readings, or apply external
sandhi. The compound is displayed in isolation.
-/

namespace Panini.Whole.ToolKrt

open Batch Certified.Nonfinite
open Certified.CaseAssignment (Expression Unexpressed)
open B063 (Count)

structure Tool where
  token : Nat
  referent : Nat
  stem : String
  gender : Grammar.Paradigm.Gender
  count : Nat
  senses : List Denotation
  deriving DecidableEq

structure Frame where
  event : Nat
  agent : Nat
  scene : B015.Scene
  efficacy : Nat → Nat
  marks : List Expression := []
  governor : Nat
  links : List (Nat × Nat)
  root : Root
  index : Nat
  sense : Meaning := .action
  main : Option (Root × Nat)
  mainAgent : Nat
  mainEvent : Nat

def Tool.noun (t : Tool) : Nouns.Entry := .ordinary t.stem t.gender

def prior (f : Frame) (t : Tool) : Designation.Input Hire.Scene :=
  ⟨⟨f.event,f.scene,t.referent,f.efficacy,.other⟩,f.marks,t.noun,t.count⟩

/-- The strongest participant is not required to be unique. -/
def Instrument (f : Frame) (t : Tool) : Prop :=
  t.referent ∈ f.scene.participants ∧ 0 < f.efficacy t.referent ∧
    ∀ y ∈ f.scene.participants, f.efficacy y ≤ f.efficacy t.referent

def Pending (f : Frame) (t : Tool) : Prop :=
  Unexpressed ⟨⟨f.event,t.referent,.instrument⟩,f.marks⟩

/-- Retain both the role and the case test. An agent can also take
the third row, and a role expressed elsewhere loses that row here. -/
def paraphrases (split : Bool) (f : Frame) (t : Tool) : List (Count × String) :=
  ((Designation.derive Hire.plan split).run (prior f t)).filterMap
    fun ((r,_,(c,n),_,_),w) =>
      if r = .instrument ∧ c = .instr then some (n,w) else none

theorem prior_path (split : Bool) (f : Frame) (t : Tool) (n : Count) (w : String) :
    (n,w) ∈ paraphrases split f t ↔
      ∃ y z h, ((.instrument,y,(.instr,n),z,h),w) ∈
        (Designation.derive Hire.plan split).run (prior f t) := by
  rw [paraphrases,List.mem_filterMap]
  constructor
  · rintro ⟨⟨⟨r,y,⟨c,m⟩,z,h⟩,v⟩,a,b⟩
    change (if r = .instrument ∧ c = .instr then some (m,v) else none) = some (n,w) at b
    split at b
    · next e =>
      obtain ⟨rfl,rfl⟩ := e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj b)
      exact ⟨y,z,h,a⟩
    · contradiction
  · rintro ⟨y,z,h,a⟩
    exact ⟨_,a,rfl⟩

/-- Invert the complete nominal path independently by reading the word. -/
theorem prior_iff (split : Bool) (f : Frame) (t : Tool) (n : Count) (w : String) :
    (n,w) ∈ paraphrases split f t ↔
      Instrument f t ∧ Pending f t ∧ Nominal.Numbered t.count n ∧
        (B063.Case.instr,n) ∈ Nouns.analyze t.noun w := by
  rw [prior_path,Designation.inverse,Unknown.identify_iff]
  simp [Hire.plan,Hire.Allows,Hire.Best,Designation.CaseFor,Designation.arg,
    Arguments.row,prior,Instrument,Pending]

def Usable (f : Frame) (t : Tool) :=
  Instrument f t ∧ Pending f t ∧ t.noun.Available ∧ 0 < t.count

theorem has_paraphrase (split : Bool) (f : Frame) (t : Tool) :
    (∃ n w, (n,w) ∈ paraphrases split f t) ↔ Usable f t := by
  simp only [prior_iff]
  let a : Nouns.Request := ⟨t.noun,.instr,t.count⟩
  have ready : t.noun.Available ∧ 0 < t.count ↔
      ∃ w, w ∈ (Nouns.inflect split).outputs a := by
    simp only [Pass.realizes]
    exact (Nouns.inflect split).progress a |>.trans
      ⟨fun ⟨h,w,k⟩ => ⟨w,h,k⟩,fun ⟨w,h,k⟩ => ⟨h,w,k⟩⟩
  simp only [Nouns.reverse] at ready
  rw [Usable,ready]
  exact ⟨fun ⟨n,w,i,p,k,h⟩ => ⟨i,p,w,n,k,h⟩,
    fun ⟨i,p,w,n,k,h⟩ => ⟨n,w,i,p,k,h⟩⟩

inductive Source where
  | strike | moisten | hand | own
  deriving DecidableEq

def Source.number : Source → Nat
  | .strike => 37
  | .moisten => 38
  | .hand => 39
  | .own => 40

def Trigger (f : Frame) (t : Tool) : Source → Prop
  | .strike => f.root = .han
  | .moisten => f.root = .pish ∧ Denotation.moistener ∈ t.senses
  | .hand => (f.root = .vrtCaus ∨ f.root = .grah) ∧ Denotation.hand ∈ t.senses
  | .own => f.root = .push ∧ (Denotation.self ∈ t.senses ∨
      Denotation.possession ∈ t.senses ∨ Denotation.kin ∈ t.senses ∨
      Denotation.wealth ∈ t.senses)

def Same (f : Frame) : Prop :=
  f.main = some (f.root,f.index) ∧ f.agent = f.mainAgent ∧
  f.event = f.mainEvent ∧ f.sense = .action

/-- The occurrence used in the paraphrase supplies both the word and
the lexical analysis of the upapada. -/
def companion (f : Frame) (t : Tool) (w : String) : Echo :=
  let input : Input := {root := f.root,sense := f.sense,out := .defer}
  {q := {i := {input with out := .build (attach input .namul)},role := .instrument,
         lemma := t.stem,word := w,after := w,senses := t.senses},
   entry := f.index,main := f.main,agent := f.agent,mainAgent := f.mainAgent,
   event := f.event,mainEvent := f.mainEvent}

def propose (e : Echo) : Source → Bool
  | .strike => strike e
  | .moisten => instrument e [.pish] [.moistener]
  | .hand => instrument e [.vrtCaus,.grah] [.hand]
  | .own => instrument e [.push] own

theorem proposal_iff (f : Frame) (t : Tool) (w : String) (s : Source) :
    propose (companion f t w) s = true ↔ Trigger f t s ∧ Same f := by
  cases s <;> first
    | rw [propose,exactStrike.iff_spec]
    | rw [propose,exactMoisten.iff_spec]
    | rw [propose,exactHand.iff_spec]
    | rw [propose,exactOwn.iff_spec]
  all_goals
    simp [StrikeSpec,MoistenSpec,HandSpec,OwnSpec,Trigger,Same,Linked,Controlled,
      Takes,Form,companion,attach,and_assoc]

theorem exclusive_source (f : Frame) (t : Tool) (s r : Source)
    (a : Trigger f t s) (b : Trigger f t r) : s = r := by
  cases s <;> cases r <;> simp_all [Trigger]

def grade : Root → String
  | .han => "ghāt"
  | .pish => "peṣ"
  | .vrtCaus => "vart"
  | .grah => "grāh"
  | .push => "poṣ"
  | _ => ""

theorem graded (f : Frame) (t : Tool) (s : Source) (a : Trigger f t s) :
    grade f.root ≠ "" ∧ baseParts f.root = [.base f.root] := by
  cases s <;> simp [Trigger] at a
  · rw [a]; decide
  · rw [a.1]; decide
  · rcases a.1 with h|h <;> rw [h] <;> decide
  · rw [a.1]; decide

open Certified.Coordination (Plan Gerund upapadaDecision)

def am : Certified.Coordination.Suffix :=
  ⟨"ṇamul",(Bhuj.suffixText .namul).toList⟩

def dependency (f : Frame) (t : Tool) (s : Source) : Gerund :=
  let pair : Certified.Coordination.Pair :=
    ⟨⟨t.token,t.stem,none⟩,⟨f.governor,grade f.root,none⟩,f.links⟩
  ⟨⟨⟨pair,[]⟩,[(t.token,f.governor)]⟩,
    if Bhuj.avyaya .namul then [f.governor] else [],
    .thirdFourth s.number,[am],am⟩

def Related (f : Frame) (t : Tool) :=
  t.token ≠ f.governor ∧
    ((t.token,f.governor) ∈ f.links ∨ (f.governor,t.token) ∈ f.links)

def join (f : Frame) (t : Tool) : Plan := .join .tatpurusa [t.token,f.governor]

/-- Membership in the series is computed from the actual suffix source.
Even a full instrumental paraphrase cannot justify a separate gerund. -/
theorem mandatory (f : Frame) (t : Tool) (s : Source) (p : Plan) :
    upapadaDecision ⟨dependency f t s,p⟩ = true ↔ Related f t ∧ p = join f t := by
  have av := (Bhuj.stable .namul).2.2.1
  have text : Bhuj.suffixText .namul = "am" := (Bhuj.affix .namul).2.2.2.2.2.1
  rw [Certified.Coordination.before_series]
  · simp [Certified.Coordination.restrictionSpec,Certified.Coordination.Bound,
      Certified.Coordination.Upapada,Certified.Coordination.Compatible,
      Certified.Coordination.Pair.ids,dependency,am,av,text,Related,join]
  · simp [dependency,av]
  · cases s <;> simp [Certified.Coordination.Series,dependency,Source.number]

def Independent (f : Frame) :=
  f.agent ∈ f.scene.participants ∧ ∀ y, (y,f.agent) ∉ f.scene.controls

def sources (f : Frame) (t : Tool) (w : String) : List Source :=
  if B015.baseAgent f.scene f.agent = some .kartr then
    [Source.strike,.moisten,.hand,.own].filter fun s =>
      propose (companion f t w) s && upapadaDecision ⟨dependency f t s,join f t⟩
  else []

def Verbal (f : Frame) (t : Tool) (s : Source) :=
  Independent f ∧ Trigger f t s ∧ Same f ∧ Related f t

theorem sources_iff (f : Frame) (t : Tool) (w : String) (s : Source) :
    s ∈ sources f t w ↔ Verbal f t s := by
  have mem : s ∈ [Source.strike,.moisten,.hand,.own] := by cases s <;> decide
  have hagent : Independent f ↔ B015.baseAgent f.scene f.agent = some .kartr :=
    (B015.independent_agent f.scene f.agent).symm
  simp only [sources,Verbal,hagent]
  split
  · next h => simp [h,mem,proposal_iff,mandatory,and_assoc]
  · next h => simp [h]

structure Output where
  tool : Nat
  address : Root × Nat
  agent : Nat
  event : Nat
  marked : Result
  compound : String
  deriving DecidableEq

abbrev Trace := Tool × Source × Count × String

def finish (f : Frame) (t : Tool) (w : String) : Output :=
  let e := companion f t w
  ⟨t.referent,(e.q.i.root,e.entry),e.agent,e.event,e.q.i.out,
   e.q.lemma ++ grade e.q.i.root ++ Bhuj.suffixText .namul⟩

/-- The output specifies the accompanying verb's lexical address and the
isolated compound independently of the proposal constructor. -/
def Realizes (f : Frame) (t : Tool) (o : Output) :=
  f.main = some o.address ∧ o.tool = t.referent ∧ o.agent = f.mainAgent ∧
  o.event = f.mainEvent ∧ o.marked = .build [.base o.address.1,.affix .namul] ∧
  o.compound = t.stem ++ grade o.address.1 ++ "am"

theorem finish_iff (f : Frame) (t : Tool) (s : Source) (w : String) (o : Output)
    (v : Verbal f t s) : finish f t w = o ↔ Realizes f t o := by
  have b := (graded f t s v.2.1).2
  obtain ⟨main,agent,event,_⟩ := v.2.2.1
  have text : Bhuj.suffixText .namul = "am" := (Bhuj.affix .namul).2.2.2.2.2.1
  constructor
  · rintro rfl
    simp [Realizes,finish,companion,attach,main,agent,event,b,text]
  · rcases o with ⟨r,a,u,k,m,c⟩
    simp only [Realizes,main,Option.some.injEq]
    rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    simp [finish,companion,attach,agent,event,b,text]

/-- Structural termination. One pass over a finite list of tools. For each
tool, the total nominal generator checks six roles, then each surviving
instrumental history incurs at most four source tests. No closure
iteration, count bound or guessed fuel. -/
def run (split : Bool) (f : Frame) (tools : List Tool) : List (Trace × Output) :=
  tools.flatMap fun t =>
    (paraphrases split f t).flatMap fun (n,w) =>
      (sources f t w).map fun s => ((t,s,n,w),finish f t w)

def Licensed (f : Frame) (tools : List Tool) (trace : Trace) (o : Output) :=
  let (t,s,n,w) := trace
  t ∈ tools ∧ Instrument f t ∧ Pending f t ∧ Nominal.Numbered t.count n ∧
    (B063.Case.instr,n) ∈ Nouns.analyze t.noun w ∧ Verbal f t s ∧ Realizes f t o

theorem run_iff (split : Bool) (f : Frame) (tools : List Tool) (trace : Trace) (o : Output) :
    (trace,o) ∈ run split f tools ↔ Licensed f tools trace o := by
  rcases trace with ⟨t,s,n,w⟩
  simp only [run,List.mem_flatMap,Prod.exists,List.mem_map,Prod.mk.injEq,Licensed]
  constructor
  · rintro ⟨_,ht,_,_,hp,_,hs,⟨rfl,rfl,rfl,rfl⟩,rfl⟩
    obtain ⟨i,p,k,a⟩ := (prior_iff ..).mp hp
    have v := (sources_iff ..).mp hs
    exact ⟨ht,i,p,k,a,v,(finish_iff _ _ _ _ _ v).mp rfl⟩
  · rintro ⟨ht,i,p,k,a,v,fo⟩
    exact ⟨t,ht,n,w,(prior_iff ..).mpr ⟨i,p,k,a⟩,s,(sources_iff ..).mpr v,
      ⟨rfl,rfl,rfl,rfl⟩,(finish_iff _ _ _ _ _ v).mpr fo⟩

def Domain (f : Frame) (tools : List Tool) :=
  ∃ t ∈ tools, Usable f t ∧ ∃ s, Verbal f t s

theorem progress (split : Bool) (f : Frame) (tools : List Tool) :
    Domain f tools ↔ ∃ trace o, Licensed f tools trace o := by
  constructor
  · rintro ⟨t,ht,u,s,v⟩
    obtain ⟨n,w,h⟩ := (has_paraphrase split f t).mpr u
    obtain ⟨i,p,k,a⟩ := (prior_iff ..).mp h
    exact ⟨(t,s,n,w),finish f t w,ht,i,p,k,a,v,(finish_iff _ _ s w _ v).mp rfl⟩
  · rintro ⟨⟨t,s,n,w⟩,o,ht,i,p,k,a,v,_⟩
    exact ⟨t,ht,(has_paraphrase split f t).mp ⟨n,w,(prior_iff ..).mpr ⟨i,p,k,a⟩⟩,s,v⟩

def grammar (split : Bool) (f : Frame) : Pass (List Tool) Trace Output where
  accepts := Domain f
  allows := Licensed f
  run := run split f
  checked := run_iff split f
  progress := progress split f

theorem total (split : Bool) (f : Frame) (tools : List Tool) :
    run split f tools ≠ [] ↔ Domain f tools := ((grammar split f).productive tools).symm


/-- Recover both the lexical instrument and the accompanying verb from a
successful trace, including the homonym index and the nominal reading.
Replaying under either pause policy gives the same relation. -/
theorem recover {f : Frame} {tools : List Tool} {t : Tool} {s : Source}
    {n : Count} {w : String} {o : Output} {split : Bool}
    (h : ((t,s,n,w),o) ∈ run split f tools) :
    (t.noun,.instr,n) ∈ Unknown.identify w ∧
    f.main = some o.address ∧ o.address = (f.root,f.index) ∧
    o.tool = t.referent ∧ o.agent = f.agent ∧ o.event = f.event ∧
    (∀ r, Trigger f t r → r = s) ∧
    (∀ p, ((t,s,n,w),o) ∈ run p f tools) := by
  have lic := (run_iff ..).mp h
  obtain ⟨ht,i,j,l,m,v,a⟩ := lic
  have b := (finish_iff _ _ s w o v).mpr a
  subst o
  exact ⟨(Unknown.identify_iff ..).mpr m,a.1,rfl,rfl,rfl,rfl,
    fun r d => exclusive_source _ _ _ _ d v.2.1,fun p => (run_iff ..).mpr ⟨ht,i,j,l,m,v,a⟩⟩

/-- A prior mark at the same event and participant matters only if
it expresses the instrumental role through an effective channel. -/
theorem already_expressed {f : Frame} {tools : List Tool} {t : Tool} {s : Source}
    {n : Count} {w : String} {o : Output} {split : Bool} {m : B024.Exponent}
    (seen : ⟨⟨f.event,t.referent,.instrument⟩,some m⟩ ∈ f.marks) (ne : m ≠ .sup) :
    ((t,s,n,w),o) ∉ run split f tools := by
  intro h
  have pending : Pending f t := ((run_iff ..).mp h).2.2.1
  have k := pending _ seen rfl
  cases m <;> simp_all

private def sample (r : Root) : Frame :=
  {event := 7,agent := 1,scene := ⟨[1,2,3],[(1,2),(1,3)],[],[]⟩,
   efficacy := fun x => if x = 1 then 0 else 3,
   governor := 9,links := [(8,9),(9,10)],root := r,index := 23,
   main := some (r,23),mainAgent := 1,mainEvent := 7}

private def arrow : Tool := ⟨8,2,"śara",.masc,1,[]⟩
private def oil : Tool := ⟨8,2,"taila",.neuter,1,[.moistener]⟩
private def hand : Tool := ⟨8,2,"hasta",.masc,1,[.hand]⟩
private def money : Tool := ⟨8,2,"dhana",.neuter,1,[.wealth]⟩

private def display (f : Frame) (ts : List Tool) :=
  (run false f ts).map fun ((_,s,_,w),o) => (s.number,w,o.compound)

theorem examples :
    display (sample .han) [arrow] = [(37,"śareṇa","śaraghātam")] ∧
    display (sample .pish) [oil] = [(38,"tailena","tailapeṣam")] ∧
    display (sample .vrtCaus) [hand] = [(39,"hastena","hastavartam")] ∧
    display (sample .grah) [hand] = [(39,"hastena","hastagrāham")] ∧
    display (sample .push) [money] = [(40,"dhanena","dhanapoṣam")] := by
  decide +kernel

/-- Two independent maximal candidates survive separately. An earlier
compound expressing the first relation only removes that participant. -/
theorem tied :
    let other : Tool := ⟨10,3,"kara",.masc,2,[.hand]⟩
    let both := [hand,other]
    display (sample .grah) both =
      [(39,"hastena","hastagrāham"),(39,"karābhyām","karagrāham")] ∧
    display {sample .grah with marks := [⟨⟨7,2,.instrument⟩,some .compound⟩]} both =
      [(39,"karābhyām","karagrāham")] := by
  decide +kernel

theorem rejects :
    let q := sample .pish
    display {q with main := none} [oil] = [] ∧
    display {q with main := some (.han,23)} [oil] = [] ∧
    display {q with main := some (.pish,24)} [oil] = [] ∧
    display {q with mainEvent := 8} [oil] = [] ∧
    display {q with mainAgent := 2} [oil] = [] ∧
    display {q with links := [(8,10)]} [oil] = [] ∧
    display {q with efficacy := fun x => if x = 3 then 4 else 1} [oil] = [] ∧
    display {q with marks := [⟨⟨7,2,.instrument⟩,some .krt⟩]} [oil] = [] ∧
    display q [{oil with senses := [.other]}] = [] ∧
    display q [{oil with count := 0}] = [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

end Panini.Whole.ToolKrt
