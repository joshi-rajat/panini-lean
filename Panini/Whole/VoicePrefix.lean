import Panini.Whole.SanVoice
import Panini.Whole.KitSan
import Panini.Whole.CopyStem
import Panini.Whole.PrefixStack
import Panini.Whole.PresentGrade
import Panini.Certified.AugmentBans
import Panini.Certified.StemLength
import Panini.Certified.SibilantLimits

/-!
# Which prati gives pratiśuśrūṣati?

We derive the finite verb of a synthetic wish to hear, given one immediately
preceding occurrence of prati or āṅ (key ā), its links to actions, and an
analysis of any landmark use. In the landmark reading the dependent and
prati stay outside the finite word. The verbal reading requires a link to
this very action. We reject conflicting analyses in this restricted model.

SanVoice supplies the actual ending, but no stem. KitSan has no common
entry with it. Instead we follow śru through unaugmented san, kit,
lengthening, CopyStem, the thematic seam, personal changes and suffixal
ṣ. The same event and lemma anchor both the inflection and copy. This
differs from the sic comparison in VetoRetro, where voice is supplied.
We assume an ordinary agent laṭ, no competing voice grounds or augment
exceptions, marker-stripped sa, and internal saṃhitā. We leave final s
unchanged. No stacked prefixes, external sandhi, accent, analytic wish,
or derivation of the nominal dependent.

Kāśikā 1.3.57–59 and Nyāsa 1.3.59 give the contrast with relational prati.
For the order of iṭ and kit follow the explicit argument at 7.2.12, then
the order of lengthening and doubling at 6.4.16.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.57.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.59.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.12.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.9.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.16.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.9.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.60.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.68.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.97.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.101.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.59.htm
-/

namespace Panini.Whole.VoicePrefix

open Batch Certified Derivation Grammar
open B018 (Pada)
open B126 (Form Phone)

theorem disjoint (f : SanVoice.Frame) (r : KitSan.Root) :
    SanVoice.lemmaName f ≠ r.entry.citation := by
  cases f <;> cases r <;> decide

inductive Particle where
  | prati | aa
  deriving DecidableEq

def Particle.key : Particle → String
  | .prati => "prati"
  | .aa => "ā"

structure Input where
  particle : Particle
  event : Nat
  linked : List Nat
  landmark : Bool
  actor : Personal.Party
  desirer : Nat
  pronoun : Option B018.Associate := none
  host : RootFormation.UnitKind := .root
  role : RootFormation.Relation := .object
  sense : RootFormation.PredicateKind := .want

def action (x : Input) : Certified.Particles.Action :=
  {node := x.event,root := .other "śru"}

def token (x : Input) : Stack.Token :=
  {word := x.particle.key,related := x.linked,
   sense := if x.landmark then .reference .landmark else .other}

def attached (x : Input) := Stack.marked (action x) (token x)

def gate (x : Input) :=
  if x.landmark then !attached x && Stack.designates (action x) true (token x)
  else attached x

def Construction (x : Input) : Prop :=
  if x.landmark then x.event ∉ x.linked ∧ x.particle = .prati
  else x.event ∈ x.linked

theorem attached_iff (x : Input) : attached x = true ↔ x.event ∈ x.linked := by
  have listed : x.particle.key ∈ B015.pradi := by cases x.particle <;> decide
  simp [attached,Stack.marked_iff,Stack.Member,token,action,listed]

theorem gate_iff (x : Input) : gate x = true ↔ Construction x := by
  cases h : x.landmark
  · simp [gate,Construction,h,attached_iff]
  · have kp : Stack.designates (action x) true (token x) = true ↔
        x.particle = .prati := by
      rw [Stack.is_kp]
      simp only [Stack.KP,token,h,if_true,Stack.context,B017.candidates,
        B017.referenceParticles,List.mem_append,List.mem_cons,List.not_mem_nil,
        or_false,true_and]
      cases x.particle <;> simp [Particle.key,Stack.key,and_or_left,exists_or]
    simp [gate,Construction,h,kp,← Bool.not_eq_true,attached_iff]

def frame (x : Input) : SanVoice.Frame :=
  if attached x then
    match x.particle with
    | .prati => .pratiSru
    | .aa => .aangSru
  else .relationalPratiSru

def voice (x : Input) : SanVoice.Input :=
  {frame := frame x,event := x.event,actor := x.actor,desirer := x.desirer,
   pronoun := x.pronoun,args := [],host := x.host,relation := x.role,predicate := x.sense}

def key (x : Input) := (SanVoice.wish (voice x)).word

theorem common_root (x : Input) :
    key x = "śru" ∧ SanVoice.lexical (voice x).frame = .sru := by
  simp only [key,SanVoice.wish,voice,frame]
  cases attached x <;> cases x.particle <;> exact ⟨rfl,rfl⟩

theorem agreement (x : Input) (h : Construction x) :
    attached x = !x.landmark := by
  cases b : x.landmark
  · exact (attached_iff x).mpr (by simpa [Construction,b] using h)
  · have no : x.event ∉ x.linked := (by simpa [Construction,b] using h :
        x.event ∉ x.linked ∧ x.particle = .prati).1
    exact Bool.eq_false_iff.mpr (mt (attached_iff x).mp no)

def series (x : Input) : Pada := if x.landmark then .atmane else .parasmai

-- connects: Panini.Whole.PrefixStack | Panini.Whole.SanVoice | selects | The attachment of this particle to this action controls withdrawal of the san middle exactly on the two verbal readings.
theorem selects (x : Input) (a : Personal.Agreement) (h : Construction x) :
    SanVoice.choose a (SanVoice.derivedBook (voice x) a) = series x := by
  rw [SanVoice.derived_iff]
  simp only [SanVoice.Derived,SanVoice.Stable,SanVoice.Additional,(common_root x).2,
    SanVoice.Blocked,series]
  simp only [voice,frame,agreement x h]
  cases x.landmark <;> cases x.particle <;> simp [SanVoice.Reading]

/-! The local san site. Test the unaugmented prediction independently
of kit. Read the surviving onset from the actual output of this query. -/

def interval (k : String) (insert : Bool) : AugmentBans.Query :=
  AugmentBans.trial
    {root := .lex k,host := k,affix := .san,suffix := "sa",
     citation := some ⟨[.c "ś",.c "r"],.u,[],.unspecified⟩} insert

def onset (q : AugmentBans.Query) := (q.y.body.drop q.x.host.toList.length).head?

def marker (q : AugmentBans.Query) : Retention.Request :=
  {left := [some ⟨.other,.«ś»,[.r,.u],.other⟩],suffix := .san,
   front := if q.y.augmented then .itAugment
     else if onset q == some 's' then .ordinary .s else .absent,
   result := .asK,markers := [.n]}

def kit (q : AugmentBans.Query) := Retention.sanMark Retention.openIk (marker q)

def grow (q : AugmentBans.Query) : StemLength.Verbal :=
  {stem := ⟨['S','r'],'u',[],['S','r',B151.lengthen 'u']⟩,
   affix := ⟨.san,onset q,if kit q then ['n','k'] else ['n']⟩}

def issue (k : String) (insert : Bool) :=
  let q := interval k insert
  k == "śru" && AugmentBans.run AugmentBans.san q && kit q &&
    StemLength.sanRun (grow q)

def Prepared (k : String) (insert : Bool) :=
  let q := interval k insert
  k = "śru" ∧ AugmentBans.San q ∧
    Retention.sanSpec (Retention.Ending Retention.ik) (marker q) ∧
    StemLength.SanLong (grow q)

-- connects: Panini.Certified.AugmentBans | Panini.Certified.Retention | issue_iff | The unaugmented exponent exposes the actual jhal onset needed for the open ik grant.
theorem issue_iff (k : String) (insert : Bool) :
    issue k insert = true ↔ Prepared k insert := by
  simp only [issue,Prepared,Bool.and_eq_true,beq_iff_eq,AugmentBans.exactSan.iff_spec,
    kit,Retention.exactSanOpen.iff_spec,StemLength.exactSan.iff_spec,and_assoc]

theorem only_bare (k : String) (insert : Bool) :
    Prepared k insert ↔ k = "śru" ∧ insert = false := by
  by_cases e : k = "śru"
  · subst k
    rw [← issue_iff]
    cases insert <;> decide
  · simp [Prepared,e]

def host (k : String) : B123.Host :=
  let q := interval k false
  let v := if (grow q).stem.result.getLast? == some 'U' then B123.V.uu else .u
  .two [.sh,.r] v [.s] .a []

def context : CopyStem.Context := {inside := .san}
def copy (x : Input) : CopyStem.Input :=
  (context,.root (voice x).event (host (key x)))

def doubled : Form := [.p .«ś»,.p .u,.p .«ś»,.p .r,.uu,.p .s,.p .a]

-- connects: Panini.Certified.StemLength | Panini.Whole.CopyStem | copy_result | With root lengthening before doubling only the shortened copy loses r. The second ū directly precedes suffixal s.
theorem copy_result (x : Input) (ok : Prepared (key x) false) :
    CopyStem.pipeline.run (copy x) =
      [((CopyStem.witness context (host (key x))).1,doubled)] := by
  rw [copy,CopyStem.progress context _ _ (.inl ⟨rfl,.inl rfl⟩),
    ((only_bare ..).mp ok).1]
  rfl

/-! The personal exponent is the one actually received from SanVoice.
In this laṭ inventory exactly three exponents retain pit provenance. -/

def material (e : String) : Personal.Material :=
  ⟨"",e,["ti","si","mi"].contains e⟩

theorem recover (a : Personal.Agreement) (p : Pada) :
    material (SanVoice.written a p) = Personal.realize .lat a p := by
  obtain ⟨h,n⟩ := a
  cases h <;> cases n <;> cases p <;> rfl

def spell : Phone → Char
  | .p .«ś» => 'ś' | .p .u => 'u' | .p .r => 'r' | .uu => 'ū'
  | .p .s => 's' | .p .«ṣ» => 'ṣ' | .p .a => 'a' | _ => '?'

def sign (u : Form) (e : String) : PastStems.Query :=
  PastStems.trial
    {root := .other (String.mk (u.map spell)),current := none,
     next := .other e,sarva := true} .sap

def theme (u : Form) (e : String) :=
  PresentGrade.body (PresentGrade.parseSign (sign u e).out.slot)

def lastSound (u : Form) := (u.getLast?.map Phone.radical).getD .h

/-- The right edge of this window is the s of san. The following vowel
is realized with the personal ending, outside the edited window. -/
def sharp (u : Form) := (u.take 6).set 5 (.p .«ṣ»)

def contact (u : Form) : SibilantLimits.Source :=
  {root := "śru",inAffix := true,site := {
    before := (u.take 5).map Retroflexion.Letter.simple
    focus := (u[5]?.map Retroflexion.Letter.simple).getD .other
    out := (sharp u).map Retroflexion.Letter.simple}}

def ready (u : Form) (e : String) :=
  PastStems.run PastStems.sap (sign u e) && theme u e == "a" &&
    PresentGrade.coalesces (lastSound u) && SibilantLimits.suffixS (contact u)

def Ends (u : Form) (e : String) :=
  PastStems.Sap (sign u e) ∧ theme u e = "a" ∧ lastSound u = .a ∧
    SibilantLimits.SuffixSSpec (contact u)

-- connects: Panini.Certified.PastStems | Panini.Whole.PresentGrade | ready_iff | The audible śap from the derived stem's empty slot coalesces with the san vowel, leaving just one thematic a.
theorem ready_iff (u : Form) (e : String) : ready u e = true ↔ Ends u e := by
  simp only [ready,Ends,Bool.and_eq_true,PastStems.exactSap.iff_spec,beq_iff_eq,
    PresentGrade.coalesces_iff,SibilantLimits.exactSuffixS.iff_spec,and_assoc]

theorem continues (e : String) : Ends doubled e := by
  rw [← ready_iff]
  have sap : PastStems.run PastStems.sap (sign doubled e) = true := by
    rw [PastStems.exactSap.iff_spec,PastStems.Sap]
    exact ⟨(PastStems.stem_iff _).mp rfl,(PastStems.shape_iff _ _ _ _ _).mp rfl⟩
  rw [ready,sap]
  rfl

def printWord (x : Input) (u : Form) (e : String) :=
  (if attached x then x.particle.key else "") ++ String.mk ((sharp u).map spell) ++
    VerbalStem.boundary (material e)

def expected (x : Input) (a : Personal.Agreement) :=
  (if x.landmark then "" else x.particle.key) ++ "śuśrūṣ" ++
    VerbalStem.expected .lat a (series x)

-- connects: Panini.Whole.SanVoice | Panini.Derivation.VerbalStem | print_eq | The second exponent of the voice comparison drives jh, dual and first-person changes at the thematic boundary.
theorem print_eq (x : Input) (a : Personal.Agreement) (h : Construction x) :
    printWord x doubled (SanVoice.written a (series x)) = expected x a := by
  rw [printWord,agreement x h,recover,(VerbalStem.boundary_grid ..).2.2,expected]
  cases x.landmark <;> rfl

abbrev Trace := SanVoice.Path × SanVoice.Pair × CopyStem.Trace

def run (x : Input) : List (Trace × String) :=
  if gate x && issue (key x) false then
    (SanVoice.run (voice x)).flatMap fun v =>
      ((CopyStem.pipeline.run (copy x)).filter fun b => ready b.2 v.2.2).map fun b =>
        ((v.1,v.2,b.1),printWord x b.2 v.2.2)
  else []

def Derivation (x : Input) (t : Trace) (w : String) : Prop :=
  Construction x ∧ Prepared (key x) false ∧
    SanVoice.Derives (voice x) t.1 t.2.1 ∧
    ∃ u, CopyStem.Derivation (copy x) t.2.2 u ∧ Ends u t.2.1.2 ∧
      w = printWord x u t.2.1.2

-- connects: Panini.Whole.SanVoice | Panini.Whole.CopyStem | sound_complete | The finite exponent and the actual reduced san host enter one word at the same action and lexical key.
theorem sound_complete (x : Input) (t : Trace) (w : String) :
    (t,w) ∈ run x ↔ Derivation x t w := by
  obtain ⟨p,o,b⟩ := t
  simp only [run,List.mem_ite_nil_right,Bool.and_eq_true,gate_iff,issue_iff,
    List.mem_flatMap,List.mem_map,List.mem_filter,Prod.mk.injEq,ready_iff,Derivation]
  constructor
  · rintro ⟨⟨h,k⟩,⟨_,_⟩,v,⟨_,u⟩,⟨d,r⟩,⟨rfl,rfl,rfl⟩,rfl⟩
    exact ⟨h,k,(SanVoice.sound_complete ..).mp v,u,(CopyStem.sound_complete ..).mp d,r,rfl⟩
  · rintro ⟨h,k,v,u,d,r,rfl⟩
    exact ⟨⟨h,k⟩,(p,o),(SanVoice.sound_complete ..).mpr v,(b,u),
      ⟨(CopyStem.sound_complete ..).mpr d,r⟩,⟨rfl,rfl,rfl⟩,rfl⟩

def Domain (x : Input) : Prop := Construction x ∧ SanVoice.Domain (voice x)

theorem admitted (x : Input) : Prepared (key x) false :=
  (only_bare ..).mpr ⟨(common_root x).1,rfl⟩

def history (x : Input) (a : Personal.Agreement) : Trace :=
  let v := SanVoice.finish (voice x) a
  (v.1,v.2,(CopyStem.witness context (host (key x))).1)

theorem progress (x : Input) (h : Domain x) :
    ∃ a, Personal.controller x.actor x.pronoun = some a ∧
      run x = [(history x a,expected x a)] := by
  obtain ⟨a,c,r⟩ := SanVoice.progress (voice x) h.2
  refine ⟨a,c,?_⟩
  have go := (gate_iff x).mpr h.1
  have start := (issue_iff ..).mpr (admitted x)
  have ok (e : String) := (ready_iff ..).mpr (continues e)
  have written : (SanVoice.finish (voice x) a).2.2 = SanVoice.written a (series x) := by
    simp only [SanVoice.finish,selects x a h.1]
  simp only [run,go,start,Bool.and_self,if_true,r,copy_result x (admitted x),
    List.flatMap_cons,List.flatMap_nil,List.filter_cons,ok,List.filter_nil,List.map_cons,
    List.map_nil,List.append_nil,history,written,print_eq x a h.1]

theorem accepts (x : Input) (t : Trace) (w : String) (h : Derivation x t w) : Domain x := by
  obtain ⟨g,_,v,_⟩ := h
  exact ⟨g,(SanVoice.grammar.progress _).mpr ⟨_,_,v⟩⟩

def grammar : Pass Input Trace String where
  accepts := Domain
  allows := Derivation
  run := run
  checked := sound_complete
  progress x := by
    constructor
    · intro h
      obtain ⟨a,_,r⟩ := progress x h
      exact ⟨history x a,expected x a,(sound_complete ..).mp (by rw [r]; simp)⟩
    · rintro ⟨t,w,h⟩
      exact accepts x t w h

theorem rejection (x : Input) : run x = [] ↔ ¬ Domain x := by
  change grammar.run x = [] ↔ ¬ grammar.accepts x
  rw [grammar.productive]
  simp

/-- Independent of the voice books, copy, marker tests and boundary
implementation. Count and reference are read directly from the input. -/
def Surface (x : Input) (w : String) :=
  Construction x ∧ x.host = .root ∧ x.sense = .want ∧
    x.desirer = x.actor.id ∧ x.role = .object ∧
    ∃ n, Personal.CountFits x.actor.count n ∧
      w = expected x ⟨B018.agree x.actor.id x.pronoun,n⟩

-- connects: Panini.Whole.PrefixStack | Panini.Derivation.VerbalStem | surface_iff | Action links and a separately analysed landmark yield the exact finite spelling over all nine ordinary cells.
theorem surface_iff (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Surface x w := by
  constructor
  · intro hw
    obtain ⟨t,d⟩ := (grammar.realizes ..).mp hw
    have h := accepts x t w d
    obtain ⟨⟨p,n⟩,c,r⟩ := progress x h
    obtain ⟨e,f⟩ := (Personal.controller_iff ..).mp c
    subst p
    have q := (sound_complete ..).mpr d
    rw [r,List.mem_singleton,Prod.mk.injEq] at q
    exact ⟨h.1,h.2.1.1,h.2.1.2.1,h.2.1.2.2.1,h.2.1.2.2.2,n,f,q.2⟩
  · rintro ⟨g,b,d,id,obj,n,f,rfl⟩
    have c := (Personal.controller_iff x.actor x.pronoun _ n).mpr ⟨rfl,f⟩
    have pos : x.actor.count ≠ 0 := by
      intro zero
      rw [(Personal.controller_missing ..).mpr zero] at c
      contradiction
    obtain ⟨a,ca,r⟩ := progress x ⟨g,⟨b,d,id,obj⟩,pos⟩
    obtain rfl := Option.some.inj (ca.symm.trans c)
    change _ ∈ (run x).map Prod.snd
    rw [r]
    simp

/-- Fixed sequence of finite scans and edits. Neither the controller
nor the single copying site branches, regardless of the input counts. -/
theorem bound (x : Input) : (run x).length ≤ 1 := by
  by_cases h : Domain x
  · obtain ⟨_,_,r⟩ := progress x h
    rw [r]
    exact Nat.le_refl 1
  · rw [(rejection x).mpr h]
    exact Nat.zero_le 1

def verbal : Input :=
  {particle := .prati,event := 8,linked := [9,8],landmark := false,
   actor := ⟨2,1⟩,desirer := 2}

def relational : Input := {verbal with linked := [9],landmark := true}

def speaker (x : Input) : Input :=
  {x with pronoun := some ⟨.asmad,2,.understood⟩}

theorem cited :
    grammar.outputs verbal = ["pratiśuśrūṣati"] ∧
    grammar.outputs {verbal with particle := .aa} = ["āśuśrūṣati"] ∧
    grammar.outputs relational = ["śuśrūṣate"] :=
  ⟨rfl,rfl,rfl⟩

theorem boundary_change :
    grammar.outputs (speaker verbal) = ["pratiśuśrūṣāmi"] ∧
    grammar.outputs (speaker relational) = ["śuśrūṣe"] ∧
    grammar.outputs {relational with actor := ⟨2,2⟩} = ["śuśrūṣete"] ∧
    grammar.outputs {verbal with actor := ⟨2,2⟩} = ["pratiśuśrūṣatas"] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem controls :
    grammar.outputs {verbal with linked := [9]} = [] ∧
    grammar.outputs {relational with linked := [8]} = [] ∧
    grammar.outputs {relational with particle := .aa} = [] ∧
    grammar.outputs {verbal with desirer := 3} = [] ∧
    grammar.outputs {verbal with host := .withPreverb} = [] ∧
    grammar.outputs {verbal with actor := ⟨2,0⟩} = [] ∧
    issue "śru" true = false ∧
    "pratiśuśrūṣate" ∉ grammar.outputs verbal ∧
    "śuśrūṣāmi" ∉ grammar.outputs (speaker relational) ∧
    "śuśrusate" ∉ grammar.outputs relational := by decide

end Panini.Whole.VoicePrefix
