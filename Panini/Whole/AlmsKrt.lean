import Panini.Whole.FirstKrt
import Panini.Whole.MakeKrt
import Panini.Whole.Lyap
import Panini.Whole.Nominal
import Panini.Whole.Alternating
import Panini.Whole.Retention
import Panini.Whole.ObjectsFromEvents
import Panini.Certified.PronounScope
import Panini.Certified.NasalPositions
import Panini.Certified.CaseAssignment

/-!
# What disappears before cara?

The object in bhikṣāṃ carati and the prior act in ādāya carati have
different histories. Only the first gives a competing aṇ. A case-ending
trace distinguishes the number of the object even when the finished
word cannot. Kara.motion starts with the roles and the prepared ādāya.
Here we start from the event analyses and finish with the masculine
case paradigm at pause.

* Kāśikā and Nyāsa on 3.2.17 give bhikṣācaraḥ, senācaraḥ, ādāyacaraḥ.
  The first two are objects. For ādāya we take the anteriority reading
  with no expressed thing taken. Tattvabodhinī explains the army reading
  by entry, and stresses obligatory composition. The Laghu text on this
  page prints long cāra in the first two. We follow the short reading.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.17.htm
* Object in the sense of a chief positive aim, with case in the ordinary
  paraphrase. Each goal belongs to this action and its own actor.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.49.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.2.htm
* Earlier completion, same actor. At ā + dā the compound ends in ktvā.
  Use its avyaya status and the classical replacement with audible ya.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.21.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.40.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.37.htm
* Express the competition on the object subdomain. Distinguishing
  markers do not suffice for coexistence. They matter to the penult.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.1.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.94.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.116.htm
* Locative designation, nonfinite union, internal luk and the separate
  indeclinable route. For that last route the first singular is a
  representative of the erased sup slots, with no semantic count.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.92.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.19.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.46.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.71.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.82.htm

Scope is the 3.2.17 family with bare car and a masculine agent.
Lexical entries in those senses, semantic dependencies, principal
candidates, intention rankings and the external case are supplied.
The taking event supplies the ordinary preverb compound with ā and a
stable dā before ya. No other upapada of that act, iteration, yad,
expressed ordering or Vedic retention. The two nominal senses use
intentional unexpressed objects only. We exclude loci, independent
pacādi derivations, further competitors, address, accent and external
sandhi. The unchanged vowel + c boundary and ordinary final member
permit the Nominal pass. Its ṇatva context for the endings is already
determined by the final car. Cells away from the three citations and
changes in the inner number are grammatical predictions.
-/

namespace Panini.Whole.AlmsKrt
open Batch Certified
open B063 (Case Count)
open FirstKrt (Event)
open MakeKrt (Primary)

structure Context where
  motion : Event
  rank : Nat → Relations.Scale
  links : List (Nat × Nat)
  finite : List Nat := []
  marks : List CaseAssignment.Expression := []
  outer : Case := .nom
  count : Nat := 1

/-- Token IDs for an analysed participant or event also identify
its occurrence in the directed dependency list. -/
inductive Companion where
  | noun (id : Nat) (lemma : String) (number : Count)
  | taking (act : Event)

abbrev Input := Context × Companion

structure Member where
  token : Nat
  key : String
  accusative : Option Count
  deriving DecidableEq

def target (x : Context) (id : Nat) : ObjectsFromEvents.Action :=
  {scene := x.motion.graph, target := id, token := x.motion.id,
   grounds := .effects .other x.motion.agent x.rank [] [], marks := x.marks}

def argument (x : Context) (id : Nat) : CaseAssignment.Argument :=
  ⟨⟨x.motion.id,id,.object⟩,x.marks⟩

def goal (x : Context) (id : Nat) (n : Count) :=
  ObjectsFromEvents.offered (target x id) &&
    CaseAssignment.assign [.object] .acc
      ⟨argument x id,n,.acc,B063.sup .acc n⟩

def Goal (x : Context) (id : Nat) :=
  id ∈ x.motion.graph.participants ∧
  Relations.Principal x.motion.graph x.motion.agent ∧
  0 < x.rank x.motion.agent id ∧
  (∀ z ∈ x.motion.graph.participants, x.rank x.motion.agent z ≤ x.rank x.motion.agent id) ∧
  CaseAssignment.Unexpressed (argument x id)

-- connects: Panini.Whole.ObjectsFromEvents | Panini.Certified.CaseAssignment | goal_iff | The actor's highest positive intentions supply just the undischarged accusative positions, at any inner number.
theorem goal_iff (x : Context) (id : Nat) (n : Count) :
    goal x id n = true ↔ Goal x id := by
  simp only [goal,Bool.and_eq_true,ObjectsFromEvents.offered_iff,
    CaseAssignment.exactObject.iff_spec]
  simp [ObjectsFromEvents.Supported,ObjectsFromEvents.Mimics,target,
    CaseAssignment.objectSpec,CaseAssignment.Reads,B063.readSupIff,argument,Goal,and_assoc]

/-- The local lexical index 1 denotes the taking root dā in ā-dā.
The preverb belongs to this earlier act, never to car. -/
def takingBase : Nonfinite.Input :=
  {pre := ["ā"],root := .other 1,out := .defer}

def takingParts := Nonfinite.attach takingBase .ktva

def before (x : Context) (e : Event) : Nonfinite.Sequence :=
  {i := {takingBase with out := .build takingParts},
   agent := e.agent, mainAgent := x.motion.agent, time := FirstKrt.finish e,
   mainTime := x.motion.start}

def Precedes (x : Context) (e : Event) :=
  Relations.Principal e.graph e.agent ∧ Relations.Principal x.motion.graph x.motion.agent ∧
    e.agent = x.motion.agent ∧ e.start + e.duration < x.motion.start

def initial (x : Context) (e : Event) :=
  FirstKrt.controls e && FirstKrt.controls x.motion && Nonfinite.earlier (before x e)

-- connects: Panini.Whole.FirstKrt | Panini.Certified.Nonfinite | initial_iff | Test the two principal candidates and compare the end of the whole taking interval to the start of moving.
theorem initial_iff (x : Context) (e : Event) :
    initial x e = true ↔ Precedes x e := by
  simp [initial,FirstKrt.controls_iff,Nonfinite.exactEarlier.iff_spec,
    Nonfinite.EarlierSpec,Nonfinite.Prior,Nonfinite.Takes,Nonfinite.Form,before,
    takingParts,Nonfinite.attach,takingBase,FirstKrt.finish,Precedes,and_assoc]

def oldSuffix (x : Context) (e : Event) :=
  if initial x e then takingParts.getLast? else none

def boundary (x : Context) (e : Event) : NasalPositions.Compound :=
  ⟨.indeclinable "ā",true,
   if oldSuffix x e == some (.affix .ktva) then Lyap.label .ktva else ""⟩

def replace (x : Context) (e : Event) :=
  CompoundGender.check NasalPositions.absolutive
    ⟨boundary x e,(Lyap.label .lyap,[.listed .y,.listed .a])⟩

def unchangedName (x : Context) (e : Event) :=
  PronounScope.via .byIdentity
    (if oldSuffix x e == some (.affix .ktva) then [.primary .ktva] else [])

def taking (x : Context) (e : Event) : Option String :=
  if replace x e && unchangedName x e then some ("ā" ++ "dā" ++ Lyap.spoken .lyap)
  else none

-- connects: Panini.Certified.NasalPositions | Panini.Certified.PronounScope | taking_iff | The same original ktvā licenses both the indeclinable analysis and the replacement that makes ādāya available.
theorem taking_iff (x : Context) (e : Event) (w : String) :
    taking x e = some w ↔ Precedes x e ∧ w = "ādāya" := by
  have changed : replace x e = true ↔ Precedes x e := by
    rw [replace,NasalPositions.exactLyap.iff_spec]
    by_cases h : initial x e = true <;>
      simp [NasalPositions.Lyap,boundary,oldSuffix,h,← initial_iff,
        show takingParts.getLast? = some (.affix .ktva) from rfl,
        show Lyap.label .ktva = "ktvā" from rfl,show Lyap.label .lyap = "lyap" from rfl]
  have named : Precedes x e → unchangedName x e = true := by
    intro p
    rw [unchangedName,PronounScope.exactKrtIdentity.iff_spec]
    refine ⟨[],.inl ?_⟩
    rw [oldSuffix,if_pos ((initial_iff ..).mpr p)]
    rfl
  have spoken : Lyap.spoken .lyap = "ya" :=
    congrArg (fun t => t.2.2) (Lyap.markers .lyap).2.2.2
  by_cases p : Precedes x e
  · simp [taking,changed,p,named p,spoken,eq_comm]
  · simp [taking,changed,p]

def prepare (x : Context) : Companion → Option Member
  | .noun id w n => if goal x id n then some ⟨id,w,some n⟩ else none
  | .taking e => (taking x e).map fun w => ⟨e.id,w,none⟩

def Grounds (x : Context) : Companion → Prop
  | .noun id _ _ => Goal x id
  | .taking e => Precedes x e

def expected : Companion → Member
  | .noun id w n => ⟨id,w,some n⟩
  | .taking e => ⟨e.id,"ādāya",none⟩

theorem prepare_iff (x : Context) (d : Companion) (m : Member) :
    prepare x d = some m ↔ Grounds x d ∧ m = expected d := by
  cases d with
  | noun id w n =>
    rw [prepare,Grounds,expected,← goal_iff x id n]
    by_cases h : goal x id n = true
    · rw [if_pos h,Option.some.injEq,and_iff_right h]
      exact eq_comm
    · simp [h]
  | taking e =>
    simp only [prepare,Option.map_eq_some',taking_iff,Grounds,expected]
    constructor
    · rintro ⟨_,⟨p,rfl⟩,rfl⟩
      exact ⟨p,rfl⟩
    · rintro ⟨p,rfl⟩
      exact ⟨_,⟨p,rfl⟩,rfl⟩

/-! The inner case belongs to the dependent. The rule's locative
mention triggers a directed designation independently of that case. -/
def frame (m : Member) : AgentNouns.Frame :=
  {base := .root "car",word := m.key,
   link := if m.accusative.isSome then .object else .otherSup}

def special (m : Member) := AgentNouns.alms (AgentNouns.attach (frame m) "ṭa")
def general (m : Member) := KrtQualifications.objectAn (AgentNouns.attach (frame m) "aṇ")

def Senses (m : Member) : Prop :=
  match m.accusative with
  | some _ => m.key = "bhikṣā" ∨ m.key = "senā"
  | none => m.key = "ādāya"

-- connects: Panini.Certified.AgentNouns | Panini.Certified.KrtQualifications | proposals | Exactly the two object readings overlap the general grant. A string ādāya carrying the object analysis fails the exception.
theorem proposals (m : Member) :
    (special m = true ↔ Senses m) ∧ (general m = true ↔ m.accusative.isSome = true) := by
  simp only [special,AgentNouns.exactAlms.iff_spec,AgentNouns.AlmsSpec,
    general,KrtQualifications.exactObjectAn.iff_spec,KrtQualifications.ObjectAn,
    MakeKrt.takes,and_true]
  cases h : m.accusative <;> simp [AgentNouns.Plain,AgentNouns.attach,frame,h,Senses]

def word (m : Member) : ClassMarkers.Word :=
  ⟨m.token,m.key,if m.accusative.isSome then .second else .first⟩

def mention (x : Context) (m : Member) : ClassMarkers.Environment :=
  ⟨⟨3,2,17⟩,x.motion.id,[⟨.seventh,if special m then [word m] else []⟩],x.links,
   ("upapada",word m)⟩

def governor (x : Context) (m : Member) : Coordination.Governor :=
  ⟨⟨⟨⟨m.token,m.key,none⟩,⟨x.motion.id,"car",none⟩,x.links⟩,x.finite⟩,
   if ClassMarkers.designate (mention x m) then [(m.token,x.motion.id)] else []⟩

def plan (x : Context) (m : Member) :=
  Coordination.Plan.join .tatpurusa [m.token,x.motion.id]

def Linked (x : Context) (m : Member) :=
  (m.token,x.motion.id) ∈ x.links ∧ m.token ≠ x.motion.id ∧
    m.token ∉ x.finite ∧ x.motion.id ∉ x.finite

def joinable (x : Context) (m : Member) :=
  Coordination.regular ⟨governor x m,plan x m⟩

-- connects: Panini.Certified.ClassMarkers | Panini.Certified.Coordination | join_iff | Only the designated occurrence in the successful proposal can head the compulsory two-member plan.
theorem join_iff (x : Context) (m : Member) :
    joinable x m = true ↔ Senses m ∧ Linked x m := by
  have scope : Obligation.AfterHeading ⟨3,2,17⟩ := (Obligation.inScope_iff _).mp rfl
  have edge : (m.token,x.motion.id) ∈ (governor x m).upapadaOf ↔
      Senses m ∧ (m.token,x.motion.id) ∈ x.links := by
    by_cases h : Senses m <;>
      simp [governor,ClassMarkers.exactUpapada.iff_spec,ClassMarkers.Designate,
        mention,scope,(proposals m).1,h,word]
  rw [joinable,Coordination.exactUpapada.iff_spec]
  change (Coordination.Compatible (governor x m).context ∧
    (m.token,x.motion.id) ∈ (governor x m).upapadaOf) ∧ plan x m = plan x m ↔ _
  rw [edge]
  constructor
  · rintro ⟨⟨⟨a,_,b,c⟩,s,d⟩,_⟩
    exact ⟨s,d,a,b,c⟩
  · rintro ⟨s,d,a,b,c⟩
    exact ⟨⟨⟨a,.inl d,b,c⟩,s,d⟩,rfl⟩

/-! Compare the nominal branch of 17 to 1 *within* the common object
and agent domain. Both presuppose those restrictions. Only the special
prescription requires this root and one of the two words. The prior
act has no object proposal to compare. -/

open AffixCompetition in
def specialRule : Prescription :=
  ⟨⟨⟨"ṭa",⟨3,2,17⟩,false⟩,
     [.it (.c (.stop .retroflex .voiceless)) [],.sound (B008.oral .a)],.direct⟩,
   [[.rootClass "car",.construction "bhikṣā"],[.rootClass "car",.construction "senā"]]⟩

open AffixCompetition in
def defaultRule : Prescription :=
  ⟨⟨⟨"aṇ",⟨3,2,1⟩,false⟩,
     [.sound (B008.oral .a),.it (.c (.stop .retroflex .nasal)) []],.direct⟩,[[]]⟩

def contestSite (w : String) : AffixCompetition.Site :=
  ⟨[.nominal w],.verbal "car",[.rootClass "car",.construction w]⟩

open AffixCompetition in
def contest (w : String) (r : Prescription) : Contest :=
  ⟨.withParibhasas,contestSite w,specialRule,defaultRule,adjoin (contestSite w) r.suffix⟩

open AffixCompetition in
theorem same_residue :
    retained specialRule.suffix.citation = Derivation.Markers.audible (MakeKrt.log .ta) ∧
    retained defaultRule.suffix.citation = Derivation.Markers.audible (MakeKrt.log .an) ∧
    ¬ Freedom .withParibhasas specialRule.suffix defaultRule.suffix := by
  refine ⟨rfl,rfl,?_⟩
  rw [← relax_iff]
  decide

open AffixCompetition in
theorem competition (w : String) (h : w = "bhikṣā" ∨ w = "senā") :
    resolve (contest w specialRule) = true ∧ resolve (contest w defaultRule) = false := by
  have c : Conflict (contestSite w) specialRule defaultRule := by
    apply (conflict_iff ..).mp
    rcases h with rfl | rfl <;> rfl
  have rev : ¬ Conflict (contestSite w) defaultRule specialRule := by
    intro v
    exact c.2.2.2.2.2.elim fun fs p => p.2 (v.2.2.2.2.1 fs p.1)
  refine ⟨(exactCompetition.iff_spec _).mpr (.inl ⟨c,.inl ((bears_iff ..).mpr rfl)⟩),?_⟩
  rw [← Bool.not_eq_true,exactCompetition.iff_spec]
  rintro (⟨_,u | ⟨f,_⟩⟩ | ⟨v,_⟩)
  · have b := (bears_iff ..).mp u
    change adjoin (contestSite w) defaultRule.suffix = adjoin (contestSite w) specialRule.suffix at b
    have ne : defaultRule.suffix ≠ specialRule.suffix := by decide
    simp [adjoin,contestSite,ne] at b
  · exact same_residue.2.2 f
  · exact rev v

/-- Only called after the special grant and the linked compound plan.
The general grant is recorded even when its affix cannot survive. -/
def pick (m : Member) : Option Primary :=
  if general m then
    if AffixCompetition.resolve (contest m.key defaultRule) then some .an
    else if AffixCompetition.resolve (contest m.key specialRule) then some .ta else none
  else some .ta

-- connects: Panini.Certified.AgentNouns | Panini.Certified.AffixCompetition | priority | Every licensed object has an aṇ competitor and loses it through same-form blocking. The absolutive takes ṭa directly.
theorem priority (m : Member) (h : special m = true) :
    pick m = some .ta ∧ general m = m.accusative.isSome := by
  have g := Bool.eq_iff_iff.mpr (proposals m).2
  have s := (proposals m).1.mp h
  refine ⟨?_,g⟩
  cases a : m.accusative with
  | none => simp [pick,g,a]
  | some n =>
    simp [Senses,a] at s
    simp [pick,g,a,(competition m.key s).1,(competition m.key s).2]

def site (k : Primary) : VerbAlternation.Site :=
  ⟨['c'],'a',['r'],MakeKrt.affix k,['c','A','r'],false,false⟩

def head (k : Primary) :=
  (if VerbAlternation.penultRun (site k) then "cār" else "car") ++ MakeKrt.residue k

-- connects: Panini.Whole.MakeKrt | Panini.Certified.VerbAlternation | grade | The two affixes leave a but the erased marker of the defeated proposal alone would lengthen car.
theorem grade (k : Primary) :
    (VerbAlternation.Penult (site k) ↔ k = .an) ∧
    head k = if k = .an then "cāra" else "cara" := by
  have p : VerbAlternation.Penult (site k) ↔ k = .an := by
    rw [← VerbAlternation.exactPenult.iff_spec]
    cases k <;> decide
  refine ⟨p,?_⟩
  simp only [head,(VerbAlternation.exactPenult.iff_spec _).trans p,(MakeKrt.history k).2.1]
  split <;> rfl

/-- A noun carries the inner accusative selected above. An indeclinable
carries the conventional first singular slot, which leaves no sound. -/
def dropInner (m : Member) : Bool :=
  match m.accusative with
  | some n => RootChanges.internalLuk ⟨.sup .second (Retention.number n),.pratipadika,.luk⟩
  | none => RootChanges.avyayaBase ⟨.otherAvyaya,true,.sup .first .sg,.luk⟩

theorem deletion (m : Member) : dropInner m = true := by
  cases h : m.accusative with
  | some n =>
    rw [dropInner,h]
    exact (RootChanges.exactInternal.iff_spec _).mpr ⟨.inr rfl,⟨_,_,rfl⟩,rfl⟩
  | none =>
    rw [dropInner,h]
    exact (RootChanges.exactAvyaya.iff_spec _).mpr ⟨.inr rfl,.inr ⟨_,_,rfl⟩,rfl⟩

structure Trace where
  member : Member
  competing : Bool
  suffix : Primary
  deriving DecidableEq

def entry (x : Context) (m : Member) (k : Primary) : Nominal.Request :=
  ⟨m.key ++ head k,.masc,x.outer,x.count⟩

def issue (x : Context) (m : Member) : Option (Trace × Nominal.Request) :=
  if joinable x m && dropInner m && decide (0 < x.count) then
    (pick m).map fun k => (⟨m,general m,k⟩,entry x m k)
  else none

def output (x : Context) (m : Member) : Nominal.Request :=
  ⟨m.key ++ "cara",.masc,x.outer,x.count⟩

def record (m : Member) : Trace := ⟨m,m.accusative.isSome,.ta⟩

theorem issue_iff (x : Context) (m : Member) (t : Trace) (r : Nominal.Request) :
    issue x m = some (t,r) ↔
      (Senses m ∧ Linked x m) ∧ 0 < x.count ∧ t = record m ∧ r = output x m := by
  by_cases h : joinable x m = true
  · have a := (join_iff x m).mp h
    obtain ⟨p,g⟩ := priority m ((proposals m).1.mpr a.1)
    by_cases b : 0 < x.count <;>
      simp [issue,h,deletion,p,g,a.1,a.2,b,entry,(grade .ta).2,record,output,eq_comm]
  · simp [issue,h,← join_iff]

def produce (i : Input) :=
  (prepare i.1 i.2).bind (issue i.1)

def Domain (i : Input) :=
  Grounds i.1 i.2 ∧ Senses (expected i.2) ∧ Linked i.1 (expected i.2) ∧ 0 < i.1.count

def Formed (i : Input) (t : Trace) (r : Nominal.Request) :=
  Domain i ∧ t = record (expected i.2) ∧ r = output i.1 (expected i.2)

-- connects: Panini.Certified.RootChanges | Panini.Certified.AgentNouns | form_iff | Two different internal losses and just the surviving marked suffix supply the stem and the new external request.
theorem form_iff (i : Input) (t : Trace) (r : Nominal.Request) :
    produce i = some (t,r) ↔ Formed i t r := by
  simp only [produce,Option.bind_eq_some,prepare_iff,issue_iff,Formed,Domain]
  constructor
  · rintro ⟨_,⟨g,rfl⟩,⟨s,l⟩,p,a,b⟩
    exact ⟨⟨g,s,l,p⟩,a,b⟩
  · rintro ⟨⟨g,s,l,p⟩,a,b⟩
    exact ⟨_,⟨g,rfl⟩,⟨s,l⟩,p,a,b⟩

def formation : Pass Input Trace Nominal.Request where
  accepts := Domain
  allows := Formed
  run i := (produce i).toList
  checked i t r := by rw [Option.mem_toList,Option.mem_def,form_iff]
  progress _ := ⟨fun d => ⟨_,_,d,rfl,rfl⟩,fun ⟨_,_,f⟩ => f.1⟩

theorem usable (m : Member) (s : Senses m) :
    Nominal.BaseOf (m.key ++ "cara") (m.key ++ "car") := by
  rw [← Nominal.parse_iff]
  cases h : m.accusative with
  | none =>
    simp [Senses,h] at s
    rw [s]
    rfl
  | some n =>
    simp [Senses,h] at s
    rcases s with e | e <;> rw [e] <;> rfl

theorem feeds : formation.Feeds (Nominal.grammar false) := by
  rintro i t r ⟨⟨_,s,_,k⟩,_,rfl⟩
  exact ⟨⟨_,usable _ s⟩,k⟩

def grammar := formation.chain (Nominal.grammar false) feeds

theorem continues {i : Input} {t : Trace} {r : Nominal.Request}
    (h : produce i = some (t,r)) :
    ∃ u w, ((t,r,u),w) ∈ grammar.run i :=
  formation.continues _ feeds ((formation.checked ..).mpr ((form_iff ..).mp h))

def Evidence (i : Input) (w : String) :=
  Domain i ∧ ∃ n, Nominal.Numbered i.1.count n ∧
    (i.1.outer,n) ∈ Grammar.Paradigm.analyze ((expected i.2).key ++ "cara") .masc w

-- connects: Panini.Whole.Nominal | Panini.Certified.AgentNouns | sound_complete | An external word matches the evidence exactly when the independent paradigm inverse returns the requested cell of the corresponding short-vowel compound.
theorem sound_complete (i : Input) (w : String) :
    w ∈ grammar.outputs i ↔ Evidence i w := by
  rw [Pass.realizes]
  change (∃ p : Trace × Nominal.Request × Nominal.History,
     Formed i p.1 p.2.1 ∧ Nominal.Licenses p.2.1 p.2.2 w) ↔ _
  constructor
  · rintro ⟨⟨_,r,u⟩,⟨d,_,e⟩,a⟩
    change r = output i.1 (expected i.2) at e
    subst r
    exact ⟨d,(Nominal.inverse _ _).mp ⟨u,a⟩⟩
  · rintro ⟨d,h⟩
    obtain ⟨u,a⟩ := (Nominal.inverse (output i.1 (expected i.2)) w).mpr h
    exact ⟨(_,_,u),⟨d,rfl,rfl⟩,a⟩

theorem progress (i : Input) : Domain i ↔ grammar.run i ≠ [] :=
  grammar.productive i

theorem realized (i : Input) (h : Domain i) :
    grammar.outputs i = (Nominal.grammar false).outputs (output i.1 (expected i.2)) := by
  rw [grammar,Pass.outputs_chain]
  have a := (form_iff i _ _).mpr ⟨h,rfl,rfl⟩
  change ((produce i).toList.map Prod.snd).flatMap _ = _
  rw [a]
  simp

/-- Acyclic finite checks, one stem and the established nominal pass.
Only the ablative singular pause permits two histories. -/
theorem multiplicity (i : Input) (h : Domain i) (n : Count) (a : Nominal.Numbered i.1.count n) :
    (grammar.run i).length = if i.1.outer = .abl ∧ n = .sg then 2 else 1 := by
  rw [← List.length_map (f := Prod.snd),← Pass.outputs,realized i h,Pass.outputs,List.length_map]
  exact Nominal.multiplicity false _ _ n (usable _ h.2.1) a

theorem bound (i : Input) : (grammar.run i).length ≤ 2 := by
  by_cases h : Domain i
  · obtain ⟨n,a⟩ := (Alternating.has_number _).mp h.2.2.2
    rw [multiplicity i h n a]
    split <;> decide
  · have e : grammar.run i = [] :=
      Classical.byContradiction (fun k => h ((progress _).mpr k))
    simp [e]

/-- The actual inner triplet member remains identifiable in a history.
Changing it alone never changes the set of outer words, even at a
rejected site. -/
theorem inner_erasure (x : Context) (id : Nat) (w : String) (n k : Count) (u : String) :
    u ∈ grammar.outputs (x,.noun id w n) ↔ u ∈ grammar.outputs (x,.noun id w k) := by
  simp only [sound_complete,Evidence,Domain,Grounds,Senses,expected,Linked]

theorem trace_number (x : Context) (id : Nat) (w : String) (n : Count)
    {t : Trace} {r : Nominal.Request} {h : Nominal.History} {u : String}
    (p : ((t,r,h),u) ∈ grammar.run (x,.noun id w n)) :
    t.member.accusative = some n ∧ t.competing = true ∧ t.suffix = .ta := by
  obtain ⟨⟨_,a,_⟩,_⟩ := (grammar.checked ..).mp p
  change t = record (expected (.noun id w n)) at a
  subst t
  exact ⟨rfl,rfl,rfl⟩

/-- The anterior member survives under the same suffix, with no
accusative analysis or rejected general proposal in its history. -/
theorem action_trace (x : Context) (e : Event)
    {t : Trace} {r : Nominal.Request} {h : Nominal.History} {u : String}
    (p : ((t,r,h),u) ∈ grammar.run (x,.taking e)) :
    Precedes x e ∧ t.member.key = "ādāya" ∧ t.member.accusative = none ∧
      t.competing = false ∧ t.suffix = .ta := by
  obtain ⟨⟨d,a,_⟩,_⟩ := (grammar.checked ..).mp p
  change t = record (expected (.taking e)) at a
  subst t
  exact ⟨d.1,rfl,rfl,rfl,rfl⟩

/-! Evidence examples. The IDs and clocks are constructed. -/
def walking : Context :=
  {motion := {id := 9,agent := 1,graph := {participants := [1,2,3],controls := [(1,2),(1,3)]},
              start := 6},
   rank := fun a z => if a = 1 ∧ z = 2 then 4 else 0,
   links := [(2,9),(8,9)]}

def takingAct : Event :=
  {id := 8,agent := 1,graph := {participants := [1,3],controls := [(1,3)]},
   start := 2,duration := 3}

def food := Companion.noun 2 "bhikṣā" .sg
def army := Companion.noun 2 "senā" .sg

theorem cited :
    grammar.outputs (walking,food) = ["bhikṣācaraḥ"] ∧
    grammar.outputs (walking,army) = ["senācaraḥ"] ∧
    grammar.outputs (walking,.taking takingAct) = ["ādāyacaraḥ"] := by
  decide +kernel

theorem predictions :
    grammar.outputs ({walking with outer := .instr},food) = ["bhikṣācareṇa"] ∧
    grammar.outputs ({walking with outer := .gen,count := 4},.taking takingAct) =
      ["ādāyacarāṇām"] ∧
    grammar.outputs ({walking with outer := .abl},army) = ["senācarāt","senācarād"] ∧
    grammar.outputs ({walking with outer := .acc,count := 2},.noun 2 "senā" .pl) =
      ["senācarau"] := by
  decide +kernel

theorem controls :
    grammar.outputs (walking,.noun 2 "ādāya" .sg) = [] ∧
    grammar.outputs ({walking with rank := fun _ z => z},food) = [] ∧
    grammar.outputs ({walking with marks := [⟨⟨9,2,.object⟩,some .krt⟩]},food) = [] ∧
    grammar.outputs ({walking with links := [(9,2)]},army) = [] ∧
    grammar.outputs ({walking with finite := [9]},food) = [] ∧
    grammar.outputs (walking,.taking {takingAct with agent := 3}) = [] ∧
    grammar.outputs (walking,.taking {takingAct with duration := 4}) = [] ∧
    grammar.outputs ({walking with count := 0},army) = [] ∧
    "bhikṣācāraḥ" ∉ grammar.outputs (walking,food) := by
  decide +kernel

end Panini.Whole.AlmsKrt
