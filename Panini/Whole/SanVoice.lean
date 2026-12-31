import Panini.Whole.Agreement
import Panini.Whole.Pass
import Panini.Certified.RootFormation
import Panini.Certified.Voices
import Panini.Certified.RemainingVoices

/-!
# The ordinary present alongside its synthetic desiderative

The inputs identify a simple root, the analysed construction on its left,
the desirer, the agent of the desired action, and all analysed arguments
(including silent ones) indexed by event. We compare two agentive laṭ
cells with the same ordinary controller. The first is the hypothetical
underived verb. Its ending is never attached inside the second verb.
The second is the synthetic option in 3.1.7. Only the root hosts san.

The readings below exclude denial, sam and other independent grants,
prohibitions or optional grounds. Śad is the entry for falling apart,
mṛ the ṅit entry. In these two simple presents the projected class sign
is śit. In the desiderative san intervenes, so an outer śit cannot
supply this condition at the inner seam. The argument analysis and
lexical plausibility of the wish are presupposed. No apprehension or
analytic branch, stem formation, later jh changes, sandhi or accents.
We return the two actual intermediate personal endings.

Kāśikā and Nyāsa, especially the contrast of instrument and object in
1.3.58, the relational prati of 1.3.59, and the lost causes in 1.3.62.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.7.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.45.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.57.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.58.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.59.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.60.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.61.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.62.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
-/
namespace Panini.Whole.SanVoice

open Batch Certified Grammar
open B018 (Pada)
open RemainingVoices

inductive Frame where
  | jna | anuJna | sru | pratiSru | aangSru | relationalPratiSru
  | smr | drs | sad | mr
  deriving DecidableEq, Repr

def lexical : Frame → Root
  | .jna | .anuJna => .jna
  | .sru | .pratiSru | .aangSru | .relationalPratiSru => .sru
  | .smr => .smr
  | .drs => .drs
  | .sad => .sad
  | .mr => .mr

def lemmaName : Frame → String
  | .jna | .anuJna => "jñā"
  | .sru | .pratiSru | .aangSru | .relationalPratiSru => "śru"
  | .smr => "smṛ"
  | .drs => "dṛś"
  | .sad => "śad"
  | .mr => "mṛ"

def left : Frame → List Voices.Left
  | .anuJna => [.preverb .anu]
  | .pratiSru => [.preverb .prati]
  | .aangSru => [.preverb .aang]
  | .relationalPratiSru => [.particle .prati]
  | _ => []

structure Input where
  frame : Frame
  event : Nat
  args : List (Nat × Voices.Argument)
  actor : Personal.Party
  desirer : Nat
  pronoun : Option B018.Associate := none
  host : RootFormation.UnitKind := .root
  relation : RootFormation.Relation := .object
  predicate : RootFormation.PredicateKind := .want

def wish (x : Input) : RootFormation.Context :=
  {word := lemmaName x.frame, unit := x.host, relation := x.relation,
   predicate := x.predicate, agent := x.desirer, innerAgent := x.actor.id}

def issue (x : Input) :=
  RootFormation.run RootFormation.desire ⟨wish x,.add (lemmaName x.frame) .san⟩

def Eligible (x : Input) :=
  x.host = .root ∧ x.predicate = .want ∧ x.desirer = x.actor.id ∧ x.relation = .object

theorem issue_iff (x : Input) : issue x = true ↔ Eligible x := by
  simp [issue,RootFormation.exactDesire.iff_spec,RootFormation.verbalWish,
    RootFormation.OptionOf,wish,Eligible]

/-! The specification uses roles of this event and labelled constructions.
It has no priority labels, rule numbers or previous pada as inputs. -/

def HasObject (x : Input) :=
  ∃ i a, (i,a) ∈ x.args ∧ a.event = x.event ∧ a.role = .object

def Stable (x : Input) := lexical x.frame = .jna ∧ ¬HasObject x

def Temporary (x : Input) := lexical x.frame = .sad ∨ lexical x.frame = .mr

def Prior (x : Input) := Stable x ∨ Temporary x

def Additional (x : Input) :=
  (lexical x.frame = .jna ∧ HasObject x) ∨ lexical x.frame = .sru ∨
    lexical x.frame = .smr ∨ lexical x.frame = .drs

def Blocked (x : Input) :=
  (x.frame = .anuJna ∧ HasObject x) ∨ x.frame = .pratiSru ∨ x.frame = .aangSru

def Derived (x : Input) := Stable x ∨ (Additional x ∧ ¬Blocked x)

/-! The proposed tiṅ occurrences are taken from the controller's actual cell. -/

def index (a : Personal.Agreement) (p : Pada) :=
  (Agreement.make p a.person a.number).index

def test (a : Personal.Agreement) (p : Pada) (f : Force := .allow) : Test :=
  {member := .ting (index a p), force := f}

theorem high (a : Personal.Agreement) : 9 ≤ (index a .atmane).val := by
  obtain ⟨h,n⟩ := a
  cases h <;> cases n <;> decide

theorem allowsM (a : Personal.Agreement) : acceptM (test a .atmane) :=
  ⟨rfl,rfl,.inl ⟨_,rfl,high a⟩⟩

theorem cancelsM (a : Personal.Agreement) : vetoM (test a .atmane .cancel) :=
  ⟨rfl,rfl,.inl ⟨_,rfl,high a⟩⟩

theorem allowsP (a : Personal.Agreement) : acceptP (test a .parasmai) := by
  refine ⟨rfl,rfl,.inl ⟨_,rfl,?_⟩⟩
  obtain ⟨h,n⟩ := a
  cases h <;> cases n <;> decide

def source (x : Input) (a : Personal.Agreement) : Voices.Query :=
  {root := if lexical x.frame = .jna then .jna else .other,
   event := x.event, args := x.args.map Prod.snd, left := left x.frame,
   actor := x.actor.id, proposed := .ting (index a .atmane)}

def objects (x : Input) :=
  (x.args.filter fun t => t.2.event == x.event && t.2.role == .object).map Prod.fst

theorem object_iff (x : Input) : (∃ i, i ∈ objects x) ↔ HasObject x := by
  simp [objects,HasObject,List.mem_map,and_assoc]
  constructor
  · rintro ⟨_,i,a,h,e,r,_⟩
    exact ⟨i,a,h,e,r⟩
  · rintro ⟨i,a,h,e,r⟩
    exact ⟨i,i,a,h,e,r,rfl⟩

theorem nonempty_iff (x : Input) : objects x ≠ [] ↔ HasObject x := by
  rw [← object_iff]
  cases objects x <;> simp

theorem transitive_iff (x : Input) (a : Personal.Agreement) :
    Voices.Transitive (source x a) ↔ HasObject x := by
  simp only [Voices.Transitive,Voices.Linked,source,List.mem_map,Prod.exists,HasObject]
  constructor
  · rintro ⟨b,⟨⟨i,c,mem,rfl⟩,ev⟩,role⟩
    exact ⟨i,c,mem,ev,role⟩
  · rintro ⟨i,b,mem,ev,role⟩
    exact ⟨b,⟨⟨i,b,mem,rfl⟩,ev⟩,role⟩

def durable (x : Input) (a : Personal.Agreement) := Voices.run Voices.know (source x a)

theorem durable_iff (x : Input) (a : Personal.Agreement) :
    durable x a = true ↔ Stable x := by
  have g : Voices.Grant (source x a) := ⟨rfl,.inl ⟨_,rfl,high a⟩⟩
  rw [durable,Voices.exactKnow.iff_spec,Voices.IntransitiveJna,and_iff_right g,
    transitive_iff]
  by_cases h : lexical x.frame = .jna <;> simp [source,h,Stable]

def verb (x : Input) (a : Personal.Agreement) (l : Layer) (f : Force := .allow) : Verb :=
  {root := lexical x.frame, test := test a .atmane f, layer := l,
   preverbs := Voices.chain (left x.frame), objects := objects x}

def plan (x : Input) (a : Personal.Agreement) : Plan :=
  ⟨verb x a .simple,.other,[[.«ś»]]⟩

def localCause (x : Input) (a : Personal.Agreement) :=
  sad (plan x a) || dying (plan x a)

theorem local_iff (x : Input) (a : Personal.Agreement) :
    localCause x a = true ↔ Temporary x := by
  have s : Shit (plan x a) := ⟨[.«ś»],[],rfl,by simp⟩
  have d : deathGround (plan x a) := Or.inl s
  simp only [localCause,Bool.or_eq_true,exactSad.iff_spec,exactMr.iff_spec,
    sadSpec,dyingSpec,s,d,not_true_eq_false,false_and,or_false,true_and]
  simp [plan,verb,allowsM,Temporary]

/-- Two possible prior causes, attached to the same occurrence.
The second cause actually requires the adjacent suffix marker. -/
def earlier (e : Nat) (k t : Bool) : Record where
  occurrence := e
  facts := (if k then [.semantic e] else []) ++ [.nextMarker .«ś»]
  grounds := (if k then [⟨e,0,.atmane,[.semantic e]⟩] else []) ++
    (if t then [⟨e,1,.atmane,[.nextMarker .«ś»]⟩] else [])

def priorBook (x : Input) (a : Personal.Agreement) :=
  earlier x.event (durable x a) (localCause x a)

def Surviving (r : Record) :=
  ∃ g, valid r g ∧ supported g r.facts ∧ ∀ u ∈ g.needs, survives u

theorem surviving_iff (e : Nat) (k t : Bool) : Surviving (earlier e k t) ↔ k = true := by
  cases k with
  | false => cases t <;> simp [Surviving,earlier,valid,supported,survives]
  | true =>
    refine iff_of_true ⟨⟨e,0,.atmane,[.semantic e]⟩,?_⟩ rfl
    simp [earlier,valid,supported,survives]

def request (x : Input) (a : Personal.Agreement) : DirectSan :=
  ⟨verb x a .san,priorBook x a⟩

def inheritSan (x : Input) (a : Personal.Agreement) :=
  copySan (asInheritance (request x a))

-- connects: Panini.Certified.Voices | Panini.Certified.RemainingVoices | inherit_iff | Only the semantic ground of the prior present can survive the intervening san.
theorem inherit_iff (x : Input) (a : Personal.Agreement) :
    inheritSan x a = true ↔ Stable x := by
  rw [inheritSan,exactInherit.iff_spec]
  change (Layer.san = .san ∧ Surviving (priorBook x a) ∧ acceptM (test a .atmane)) ↔ _
  simp only [priorBook,surviving_iff,durable_iff,allowsM,true_and,and_true]

theorem extra_iff (x : Input) (a : Personal.Agreement) :
    desiderative (request x a) = true ↔ Additional x := by
  rw [exactFourSan.iff_spec,sanSpec]
  change (Layer.san = .san ∧
    (lexical x.frame = .jna ∨ lexical x.frame = .sru ∨
      lexical x.frame = .smr ∨ lexical x.frame = .drs) ∧
    (lexical x.frame = .jna → objects x ≠ []) ∧
    acceptM (test a .atmane) ∧ ¬Surviving (priorBook x a)) ↔ _
  simp only [priorBook,surviving_iff,durable_iff,nonempty_iff,allowsM,
    true_and,Additional,Stable]
  cases lexical x.frame <;> simp

def veto (x : Input) (a : Personal.Agreement) :=
  let q := verb x a .san .cancel
  vetoJna q || vetoSru q

theorem veto_iff (x : Input) (a : Personal.Agreement) :
    veto x a = true ↔ Blocked x := by
  simp only [veto,Bool.or_eq_true,exactAnu.iff_spec,exactHearing.iff_spec,
    anuSpec,hearingSpec,verb,cancelsM,object_iff,true_and,and_true,Blocked]
  cases x.frame <;> simp [lexical,left,Voices.chain]

/-- The two vetoes withdraw only the extra grant. Serial 0 is reserved
for inheritance and is never withdrawn by either veto. -/
def later (e : Nat) (copy extra block : Bool) : Record where
  occurrence := e
  facts := []
  grounds := (if copy then [⟨e,0,.atmane,[]⟩] else []) ++
    (if extra then [⟨e,1,.atmane,[]⟩] else [])
  withdrawn := if block then [(e,1)] else []

def derivedBook (x : Input) (a : Personal.Agreement) :=
  later x.event (inheritSan x a) (desiderative (request x a)) (veto x a)

def choose (a : Personal.Agreement) (r : Record) : Pada :=
  if defaultRun ⟨r,test a .parasmai⟩ then .parasmai else .atmane

theorem prior_default (a : Personal.Agreement) (e : Nat) (k t : Bool) :
    defaultRun ⟨earlier e k t,test a .parasmai⟩ = true ↔ ¬(k = true ∨ t = true) := by
  rw [exactResidual.iff_spec,defaultSpec,and_iff_left (allowsP a)]
  cases k <;> cases t <;> simp [earlier,valid]

theorem later_default (a : Personal.Agreement) (e : Nat) (c d v : Bool) :
    defaultRun ⟨later e c d v,test a .parasmai⟩ = true ↔
      ¬(c = true ∨ d = true ∧ ¬v = true) := by
  rw [exactResidual.iff_spec,defaultSpec,and_iff_left (allowsP a)]
  cases c <;> cases d <;> cases v <;> simp [later,valid]

def Reading (P : Prop) : Pada → Prop
  | .parasmai => ¬P
  | .atmane => P

theorem choose_iff (a : Personal.Agreement) (r : Record) (P : Prop)
    (h : defaultRun ⟨r,test a .parasmai⟩ = true ↔ ¬P) (p : Pada) :
    choose a r = p ↔ Reading P p := by
  by_cases hp : P <;> cases p <;> simp [choose,Reading,h,hp]

theorem prior_iff (x : Input) (a : Personal.Agreement) (p : Pada) :
    choose a (priorBook x a) = p ↔ Reading (Prior x) p := by
  apply choose_iff
  rw [priorBook,prior_default,durable_iff,local_iff,Prior]

theorem derived_iff (x : Input) (a : Personal.Agreement) (p : Pada) :
    choose a (derivedBook x a) = p ↔ Reading (Derived x) p := by
  apply choose_iff
  rw [derivedBook,later_default,inherit_iff,extra_iff,veto_iff,Derived]

/-! Compare realized endings, after tiṅ assignment and the special
middle replacements, at every person and number. -/

def written (a : Personal.Agreement) (p : Pada) :=
  (Personal.realize .lat a p).ending

open AgreementEndings in
def Exponent (a : Personal.Agreement) (p : Pada) (w : String) : Prop :=
  match p with
  | .parasmai => w = Personal.spell (B062.raw .para
      (Personal.person62 a.person) (Personal.number62 a.number))
  | .atmane => middleSpec .ti ⟨Origin.cell a .atmane,w⟩ ∨
      middleSpec .thas ⟨Origin.cell a .atmane,w⟩

open AgreementEndings in
theorem written_iff (a : Personal.Agreement) (p : Pada) (w : String) :
    written a p = w ↔ Exponent a p w := by
  cases p with
  | parasmai =>
    rw [Exponent,eq_comm]
    obtain ⟨h,n⟩ := a
    cases h <;> cases n <;> rfl
  | atmane =>
    let c := Origin.cell a .atmane
    have text : (AgreementEndings.middle c).2 = written a .atmane := by
      obtain ⟨h,n⟩ := a
      cases h <;> cases n <;> rfl
    have kind : (AgreementEndings.middle c).1 = .ti ∨
        (AgreementEndings.middle c).1 = .thas := by
      obtain ⟨h,n⟩ := a
      cases h <;> cases n <;> first | exact .inl rfl | exact .inr rfl
    rw [Exponent,← exactTi.iff_spec,← exactThas.iff_spec]
    simp only [middleRun,Bool.and_eq_true,beq_iff_eq]
    have reduction (m : AgreementEndings.Middle) :
        ((c.mode.marker = some 'ṭ' ∧ c.pada = .atma) ∧
        AgreementEndings.middle c = (m,w)) ↔
        (AgreementEndings.middle c).1 = m ∧ written a .atmane = w := by
      rw [and_iff_right (show c.mode.marker = some 'ṭ' ∧ c.pada = .atma from ⟨rfl,rfl⟩),
        ← text]
      exact Prod.mk.injEq _ _ _ _ |>.to_iff
    rw [reduction,reduction,← or_and_right,and_iff_right kind]

def EndAt (x : Input) (p : Pada) (w : String) :=
  ∃ e : Agreement.Ending, Agreement.CertifiedChoice x.actor x.pronoun p e ∧
    Exponent ⟨e.person,e.number⟩ p w

-- connects: Panini.Whole.Agreement | Panini.Certified.AgreementEndings | ending_iff | The controller of the selected series fixes the personal occurrence on which middle ṭi or whole thās is realized.
theorem ending_iff (x : Input) (p : Pada) (w : String) :
    EndAt x p w ↔ ∃ a, Personal.controller x.actor x.pronoun = some a ∧ written a p = w := by
  simp only [EndAt,Agreement.controls,← written_iff]
  constructor
  · rintro ⟨e,⟨h,_⟩,r⟩
    exact ⟨_,h,r⟩
  · rintro ⟨⟨h,n⟩,ctl,r⟩
    exact ⟨Agreement.make p h n,⟨ctl,rfl⟩,r⟩

abbrev Path := Pada × Pada
abbrev Pair := String × String

def Domain (x : Input) := Eligible x ∧ x.actor.count ≠ 0

def Derives (x : Input) (t : Path) (o : Pair) :=
  Eligible x ∧ Reading (Prior x) t.1 ∧ Reading (Derived x) t.2 ∧
    EndAt x t.1 o.1 ∧ EndAt x t.2 o.2

def finish (x : Input) (a : Personal.Agreement) : Path × Pair :=
  let p := choose a (priorBook x a)
  let q := choose a (derivedBook x a)
  ((p,q),written a p,written a q)

def run (x : Input) : List (Path × Pair) :=
  if issue x then (Personal.controller x.actor x.pronoun).toList.map (finish x) else []

-- connects: Panini.Certified.RootFormation | Panini.Certified.RemainingVoices | sound_complete | Only a licensed synthetic desiderative can use the ledger of surviving and direct grants, with both finite endings checked.
-- connects: Panini.Certified.RemainingVoices | Panini.Whole.Agreement | sound_complete | The prior and post-san residues select actual series at one and the same counted and reference-sensitive cell.
theorem sound_complete (x : Input) (t : Path) (o : Pair) :
    (t,o) ∈ run x ↔ Derives x t o := by
  obtain ⟨p,q⟩ := t
  obtain ⟨u,v⟩ := o
  simp only [run,List.mem_ite_nil_right,issue_iff,List.mem_map,Option.mem_toList,
    finish,Prod.mk.injEq,Derives,ending_iff]
  constructor
  · rintro ⟨e,a,ctl,⟨rfl,rfl⟩,rfl,rfl⟩
    exact ⟨e,(prior_iff ..).mp rfl,(derived_iff ..).mp rfl,
      ⟨a,ctl,rfl⟩,⟨a,ctl,rfl⟩⟩
  · rintro ⟨e,hp,hq,⟨a,ctl,hu⟩,⟨b,ctl',hv⟩⟩
    have ab := Option.some.inj (ctl.symm.trans ctl')
    subst b
    have ep := (prior_iff x a p).mpr hp
    have eq := (derived_iff x a q).mpr hq
    exact ⟨e,a,ctl,⟨ep,eq⟩,by rw [ep,hu],by rw [eq,hv]⟩

theorem progress (x : Input) (h : Domain x) :
    ∃ a, Personal.controller x.actor x.pronoun = some a ∧ run x = [finish x a] := by
  have ok := (issue_iff x).mpr h.1
  cases c : Personal.controller x.actor x.pronoun with
  | none => exact False.elim (h.2 ((Personal.controller_missing ..).mp c))
  | some a => exact ⟨a,rfl,by simp [run,ok,c]⟩

/-- Acyclic finite scans of the arguments and two books of at most two
grounds. One possible controller produces at most one pair of endings. -/
theorem bound (x : Input) : (run x).length ≤ 1 := by
  unfold run
  cases issue x <;> cases Personal.controller x.actor x.pronoun <;> simp

def grammar : Pass Input Path Pair where
  accepts := Domain
  allows := Derives
  run := run
  checked := sound_complete
  progress x := by
    constructor
    · intro h
      obtain ⟨a,_,r⟩ := progress x h
      exact ⟨(finish x a).1,(finish x a).2,(sound_complete ..).mp (by rw [r]; simp)⟩
    · rintro ⟨p,w,e,_,_,end1,_⟩
      obtain ⟨a,c,_⟩ := (ending_iff ..).mp end1
      refine ⟨e,fun z => ?_⟩
      rw [(Personal.controller_missing ..).mpr z] at c
      contradiction

/-- At a fixed slot the two realized series never coincide. -/
theorem audible (x : Input) (t : Path) (o : Pair) (h : Derives x t o) :
    o.1 = o.2 ↔ t.1 = t.2 := by
  obtain ⟨_,_,_,l,r⟩ := h
  obtain ⟨a,c,u⟩ := (ending_iff ..).mp l
  obtain ⟨b,d,v⟩ := (ending_iff ..).mp r
  have e := Option.some.inj (c.symm.trans d)
  subst b
  rw [← u,← v]
  obtain ⟨h,n⟩ := a
  cases t.1 <;> cases t.2 <;> cases h <;> cases n <;> decide

def sample (f : Frame) (role : Voices.Role) : Input :=
  {frame := f,event := 4,actor := ⟨2,1⟩,desirer := 2,
   args := [(9,{event := 3,role := .object}),(7,{event := 4,role := role})]}

/-- The unrelated object is ignored. Changing the instrument to a silent
object changes both series with anu, but only the prior series without it. -/
theorem valency :
    run (sample .anuJna .means) = [((.atmane,.atmane),"te","te")] ∧
    run (sample .anuJna .object) = [((.parasmai,.parasmai),"ti","ti")] ∧
    run (sample .jna .object) = [((.parasmai,.atmane),"ti","te")] :=
  ⟨rfl,rfl,rfl⟩

theorem hearing :
    run (sample .pratiSru .object) = [((.parasmai,.parasmai),"ti","ti")] ∧
    run (sample .aangSru .object) = [((.parasmai,.parasmai),"ti","ti")] ∧
    run (sample .relationalPratiSru .object) = [((.parasmai,.atmane),"ti","te")] :=
  ⟨rfl,rfl,rfl⟩

theorem lost_context :
    run (sample .sad .means) = [((.atmane,.parasmai),"te","ti")] ∧
    run (sample .mr .means) = [((.atmane,.parasmai),"te","ti")] :=
  ⟨rfl,rfl⟩

theorem addressed :
    run {sample .drs .object with pronoun := some ⟨.yusmad,2,.understood⟩} =
      [((.parasmai,.atmane),"si","se")] ∧
    run {sample .drs .object with pronoun := some ⟨.yusmad,3,.understood⟩} =
      [((.parasmai,.atmane),"ti","te")] :=
  ⟨rfl,rfl⟩

theorem rejected :
    run {sample .smr .object with desirer := 3} = [] ∧
    run {sample .anuJna .object with host := .withPreverb} = [] ∧
    run {sample .sru .object with relation := .instrument} = [] ∧
    run {sample .jna .object with actor := ⟨2,0⟩} = [] :=
  ⟨rfl,rfl,rfl,rfl⟩

end Panini.Whole.SanVoice
