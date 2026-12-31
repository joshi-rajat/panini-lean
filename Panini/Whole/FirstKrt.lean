import Panini.Whole.BhujSuffix
import Panini.Certified.Nonfinite
import Panini.Certified.Relations
import Panini.Certified.AffixCompetition
import Panini.Certified.VerbAlternation
import Panini.Certified.WordJoins

/-!
# Bare kṛñ with a companion, 3.4.25–28

* [Kāśikā on 21, 25–28](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/).
  In 26 the m belongs only to the ṇamul option. For 27–28 compare the
  full meaning with what remains after omission. A separately meaningful
  act such as repositioning the head can instead qualify for 21.
* [Nyāsa, 25](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.25.htm)
  and [the two-action reading](https://www.sanskritam.world/vyakaranam/sutraani/3/4/25).
  The object is the quoted expression. We model the a-final declinable
  case of mum (6.3.67 in this project's numbering) at a member junction.
* [3.1.94](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.94.htm).
  Use the project's marker-free competition test after both positive
  grants. The general ktvā is explicit at 26. Its retention at 25 is
  a prediction of this local reading for an independently earlier
  utterance, without a claim of separate attestation.
* [7.2.10](https://ashtadhyayi.com/sutraani/7/2/10) and
  [7.2.115](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/).
  Assume aniṭ for this bare kṛ. Preserve its ṛ before kit ktvā.

One non-iterated adjunct, no prefix, no additional order word or yad
environment, no independent competition beyond 21 and 25–28. The
action analysis supplies either a separate event or a light use with
canonical content IDs. A missing shorter reading gives no equivalence.
We take the answerer's resentment to concern the linked question.
Participant dependencies, intention ranks, lexical senses and dialogue
are evidence supplied upstream. Output is a segmented derivation before
tone and sandhi. For the ordinary branch retain the companion lemma for
external syntax, with no case inflection or obligatory compound inferred.
-/
namespace Panini.Whole.FirstKrt
open Batch Certified Derivation Nonfinite
open B008 (Phone oral)

structure Event where
  id : Nat
  agent : Nat
  graph : B015.Scene
  start : Nat
  duration : Nat := 0

def finish (e : Event) := e.start + e.duration

inductive CompanionData where
  | quoted (onset : String) (referent : Nat) (verb : DoSense)
  | property (stem : String) (quality : Quality)
  | adverb (word : String)

def lemma : CompanionData → String
  | .quoted stem _ _ => stem ++ "a"
  | .property s _ | .adverb s => s

structure Question where
  id : Nat
  toSpeaker : Nat
  time : Nat

structure Reading where
  full : Nat
  reduced : Option Nat
  act : Act := .other
  speaker : Nat := 0
  turn : Nat := 0
  earlierQuestions : List Question := []
  -- Pairs of speaker and question ID.
  resentment : List (Nat × Nat) := []

inductive Relation where
  | distinct (priorEvent : Event)
  | light (interpretation : Reading)

structure Frame where
  host : List Phone
  sense : Meaning := .action
  item : CompanionData
  link : Relation
  main : Event
  speech : SpeechUse := .other
  aims : Nat → Relations.Scale := fun _ _ => 0

def kr := [Bhuj.ka,oral .vocalicR]

def controls (e : Event) := Relations.agentRun ⟨e.graph,e.agent,[.kartr]⟩

theorem controls_iff (e : Event) :
    controls e = true ↔ Relations.Principal e.graph e.agent := by
  simp [controls,Relations.exactAgent.iff_spec,Relations.agentSpec]

def ready (x : Frame) :=
  (Markers.roots .action x.host).contains B008.dukrn && x.sense == .action && controls x.main

def Ready (x : Frame) :=
  x.host = kr ∧ x.sense = .action ∧ Relations.Principal x.main.graph x.main.agent

theorem ready_iff (x : Frame) : ready x = true ↔ Ready x := by
  simp only [ready,Markers.roots_exact,List.contains_iff_mem,B008.root_recognition,
    Bool.and_eq_true,beq_iff_eq,controls_iff,Ready]
  rw [show B008.surface .root B008.dukrn = kr from rfl]
  simp [eq_comm,and_assoc]

def build (a : Suffix) : Input :=
  let i : Input := {root := .krny,out := .defer}
  {i with out := .build (attach i a)}

def seq (x : Frame) (e : Event) (a : Suffix) : Sequence :=
  {i := build a, agent := e.agent, mainAgent := x.main.agent, time := finish e,
   mainTime := x.main.start}

def temporal (x : Frame) (e : Event) :=
  e.id != x.main.id && controls e && earlier (seq x e .ktva)

def Before (x : Frame) (e : Event) :=
  e.id ≠ x.main.id ∧ Relations.Principal e.graph e.agent ∧ e.agent = x.main.agent ∧
    ∀ t, e.start ≤ t → t ≤ e.start + e.duration → t < x.main.start

theorem ends (x : Frame) (e : Event) :
    finish e < x.main.start ↔ ∀ t, e.start ≤ t → t ≤ e.start + e.duration →
        t < x.main.start := by
  unfold finish
  exact ⟨fun h _ _ l => Nat.lt_of_le_of_lt l h,
    fun h => h _ (Nat.le_add_right _ _) (Nat.le_refl _)⟩

theorem temporal_iff (x : Frame) (e : Event) : temporal x e = true ↔ Before x e := by
  simp [temporal,Before,controls_iff,exactEarlier.iff_spec,EarlierSpec,Prior,
    seq,build,Takes,Form,attach,ends,and_assoc]

theorem hasPrior (x : Frame) (e : Event) (h : Before x e) (a : Suffix) :
    DoPrior (seq x e a) a := by
  exact ⟨h.2.2.1,(ends x e).mpr h.2.2.2,rfl,rfl,_,rfl,rfl⟩

/-- The word-token has to be a foremost positive goal of this actor. -/
def objectOf (x : Frame) (e : Event) (n : Nat) :=
  Relations.wanted ⟨⟨e.graph,n,[.karman]⟩,e.agent,x.aims⟩

def QuotedObject (x : Frame) (e : Event) (n : Nat) :=
  n ∈ e.graph.participants ∧ 0 < x.aims e.agent n ∧
    ∀ y ∈ e.graph.participants, x.aims e.agent y ≤ x.aims e.agent n

theorem object_iff (x : Frame) (e : Event) (h : Before x e) (n : Nat) :
    objectOf x e n = true ↔ QuotedObject x e n := by
  simp [objectOf,Relations.exactGoal.iff_spec,Relations.wantedSpec,h.2.1,
    Relations.Maximal,QuotedObject,Nat.pos_iff_ne_zero]

def insult (x : Frame) (e : Event) (n : Nat) (v : DoSense) :=
  abuse ⟨seq x e .khamuny, if objectOf x e n then .object else .other, v, x.speech⟩

theorem insult_iff (x : Frame) (e : Event) (h : Before x e) (n : Nat) (v : DoSense) :
    insult x e n v = true ↔ QuotedObject x e n ∧ v = .utter ∧ x.speech = .invective := by
  simp [insult,exactAbuse.iff_spec,AbuseSpec,hasPrior x e h,object_iff x e h]

def flavour (x : Frame) (e : Event) (s : String) (q : Quality) :=
  taste ⟨seq x e .namul,q,s.toList,s.toList ++ ['m']⟩

theorem flavour_iff (x : Frame) (e : Event) (h : Before x e) (s : String) (q : Quality) :
    flavour x e s q = true ↔ q = .palatable := by
  simp [flavour,exactTaste.iff_spec,TasteSpec,hasPrior x e h]

/-! Only resentment of the answerer about a preceding question
addressed to that answerer can feed the 28 proposal. -/
def resents (r : Reading) :=
  r.earlierQuestions.any fun q =>
    q.toSpeaker == r.speaker && decide (q.time < r.turn) &&
      r.resentment.contains (r.speaker,q.id)

def Turns (r : Reading) :=
  r.act = .answer ∧ ∃ q ∈ r.earlierQuestions, q.toSpeaker = r.speaker ∧
    q.time < r.turn ∧ (r.speaker,q.id) ∈ r.resentment

def useOf (r : Reading) (w : String) : Manner :=
  ⟨build .namul,w,r.full,r.reduced,r.act,resents r⟩

def OrdinaryWord (w : String) :=
  w = "anyathā" ∨ w = "evam" ∨ w = "katham" ∨ w = "ittham"

def ReplyWord (w : String) := w = "yathā" ∨ w = "tathā"

theorem manner_iff (r : Reading) (w : String) :
    redundant (useOf r w) adverbs = true ↔
      OrdinaryWord w ∧ r.reduced = some r.full := by
  have h := exactManner.iff_spec (useOf r w)
  simpa [MannerSpec,Redundant,useOf,build,Takes,Form,attach,OrdinaryWord] using h

theorem reply_iff (r : Reading) (w : String) :
    reply (useOf r w) = true ↔ Turns r ∧ ReplyWord w ∧ r.reduced = some r.full := by
  simp [exactReply.iff_spec,ReplySpec,Redundant,useOf,build,Takes,Form,attach,
    Turns,ReplyWord,resents,List.any_eq_true,and_assoc]

/-! The deleted markers are needed both by 3.1.94 and by the two
subsequent adjustments. In particular ṇamul and khamuñ both leave am. -/
inductive Source where
  | prior | invective | palatable | manner | response
  deriving DecidableEq

def identity : Source → Suffix
  | .prior => .ktva
  | .invective => .khamuny
  | _ => .namul

def kh : Phone := .c (.stop .velar .voicelessAsp)
def ny : Phone := .c (.stop .palatal .nasal)

def teaching : Source → List Phone
  | .prior => Bhuj.teaching .ktva
  | .invective => [kh,oral .a,Bhuj.ma,Bhuj.nasalU,ny]
  | _ => Bhuj.teaching .namul

def blocks : Source → List ItMarkers.Block
  | .prior => Bhuj.blocks .ktva
  | .invective => [.it kh [],.sound (oral .a),.sound Bhuj.ma,.it Bhuj.nasalU [],.it ny []]
  | _ => Bhuj.blocks .namul

def log (p : Source) := Markers.parse (.affix false false) (teaching p)
def kept (p : Source) := Markers.audible (log p)

theorem accounting (p : Source) :
    Markers.source (log p) = teaching p ∧
    ItMarkers.deletionSpec ⟨blocks p,kept p⟩ ∧ AffixCompetition.retained (blocks p) = kept p := by
  refine ⟨(Markers.accounting _ _).1,(ItMarkers.exactDeletion.iff_spec _).mp ?_,?_⟩
  all_goals cases p <;> rfl

def prescription (p : Source) : AffixCompetition.Suffix :=
  let name := match identity p with
    | .ktva => "ktvā"
    | .khamuny => "khamuñ"
    | _ => "ṇamul"
  let n := match p with
    | .prior => 21
    | .invective => 25
    | .palatable => 26
    | .manner => 27
    | .response => 28
  ⟨⟨name,⟨3,4,n⟩,false⟩,blocks p,.direct⟩

def coexist (a b : Source) :=
  AffixCompetition.relax .withParibhasas (prescription a) (prescription b)

theorem marker_contrast :
    AffixCompetition.Freedom .withParibhasas (prescription .invective) (prescription .prior) ∧
    AffixCompetition.Freedom .withParibhasas (prescription .palatable) (prescription .prior) ∧
    ¬ AffixCompetition.Freedom .withParibhasas (prescription .invective)
        (prescription .palatable) := by
  simp only [← AffixCompetition.relax_iff]
  exact ⟨rfl,rfl,by decide⟩

/-- The shared earlier-action guard has succeeded before this comparison.
Both extra conditions specialize that domain. No finite or null choice. -/
def pair (p : Source) :=
  if coexist p .prior then [p,.prior] else [p]

def competing (x : Frame) (e : Event) : List Source :=
  match x.item with
  | .quoted _ n v => if insult x e n v then pair .invective else [.prior]
  | .property s q => if flavour x e s q then pair .palatable else [.prior]
  | .adverb _ => [.prior]

def special (x : Frame) (e : Event) (p : Source) : Prop :=
  match x.item with
  | .quoted _ n v => QuotedObject x e n ∧ v = .utter ∧ x.speech = .invective ∧ p = .invective
  | .property _ q => q = .palatable ∧ p = .palatable
  | .adverb _ => False

theorem competing_iff (x : Frame) (e : Event) (h : Before x e) (p : Source) :
    p ∈ competing x e ↔ p = .prior ∨ special x e p := by
  have i : pair .invective = [.invective,.prior] := rfl
  have a : pair .palatable = [.palatable,.prior] := rfl
  unfold competing special
  cases t : x.item with
  | quoted s n v =>
    by_cases yes : insult x e n v = true
    · obtain ⟨k,l,m⟩ := (insult_iff x e h n v).mp yes
      simp only [if_pos yes]
      simp [i,k,l,m,or_comm]
    · have no := mt (insult_iff x e h n v).mpr yes
      simp only [ite_cond_eq_false _ _ (eq_false yes),List.mem_singleton]
      exact ⟨Or.inl,fun z => z.elim id (fun w => False.elim (no ⟨w.1,w.2.1,w.2.2.1⟩))⟩
  | property s q =>
    by_cases yes : q = .palatable <;> simp [flavour_iff x e h,yes,a,or_comm]
  | adverb => simp

def suppressed (c : CompanionData) (r : Reading) : List Source :=
  match c with
  | .adverb w =>
      (if redundant (useOf r w) adverbs then [.manner] else []) ++
      (if reply (useOf r w) then [.response] else [])
  | _ => []

def Omissible (c : CompanionData) (r : Reading) (p : Source) : Prop :=
  match c with
  | .adverb w => r.reduced = some r.full ∧
    ((OrdinaryWord w ∧ p = .manner) ∨ (Turns r ∧ ReplyWord w ∧ p = .response))
  | _ => False

theorem suppressed_iff (c : CompanionData) (r : Reading) (p : Source) :
    p ∈ suppressed c r ↔ Omissible c r p := by
  cases c with
  | adverb w =>
    simp only [suppressed,List.mem_append,Omissible]
    by_cases h : r.reduced = some r.full
    · by_cases m : OrdinaryWord w <;> by_cases a : Turns r ∧ ReplyWord w <;>
        simp [manner_iff,reply_iff,h,m,a,← and_assoc]
    · simp [manner_iff,reply_iff,h]
  | _ => simp [suppressed,Omissible]

def select (x : Frame) : List Source :=
  if ready x then
    match x.link with
    | .distinct e => if temporal x e then competing x e else []
    | .light r => suppressed x.item r
  else []

def Licensed (x : Frame) (p : Source) :=
  Ready x ∧ match x.link with
  | .distinct e => Before x e ∧ (p = .prior ∨ special x e p)
  | .light r => Omissible x.item r p

-- connects: Panini.Certified.Relations | Panini.Certified.Nonfinite | selection | Use the independent actors, event bounds and ranked object to resolve the marked alternatives.
theorem selection (x : Frame) (p : Source) :
    p ∈ select x ↔ Licensed x p := by
  unfold select Licensed
  by_cases ok : Ready x
  · rw [if_pos ((ready_iff x).mpr ok)]
    cases h : x.link with
    | light => simp [ok,suppressed_iff]
    | distinct e =>
      by_cases t : Before x e
      · simp [ok,temporal_iff,t,competing_iff x e t]
      · simp [ok,temporal_iff,t]
  · simp [ready_iff,ok]

/-! ## From the licensed marked suffix to a segmented expression

The first part of an a-final stem is an opaque list here. Only its final
a is read by the vowel branch of the SLP1 mum operation. For the taste
branch the lexical stem directly receives m, without a kh marker.
The SLP1 encoding A for ā is local to the grade boundary.
-/

def marks (p : Source) := (Markers.deleted (log p)).map fun z => Markers.spell [z]

def junction (s : String) (p : Source) : WordJoins.Khit :=
  {init := s.toList,last := 'a',itLetters := marks p,out := s.toList ++ ['a','m']}

theorem insertion (s : String) :
    WordJoins.Mum (junction s .invective) ∧ ¬ WordJoins.Mum (junction s .palatable) := by
  have eq : WordJoins.mum (junction s .invective) =
      ((s.toList ++ ['a','m']) == (s.toList ++ ['a','m'])) := by
    simp [WordJoins.mum,junction,show marks .invective = ["kh","u̐","ñ"] from rfl,
      WordJoins.environment,WordJoins.brief,B147.vowel,B147.shortSound]
    rfl
  rw [← WordJoins.exactMum.iff_spec,← WordJoins.exactMum.iff_spec,eq]
  exact ⟨by simp,fun h => Bool.noConfusion (show false = true from h)⟩

def memberText (c : CompanionData) (p : Source) :=
  match c,p with
  | .quoted stem _ _,.invective =>
    let q := junction stem p
    if WordJoins.mum q then q.out else (lemma c).toList
  | .property stem _,.palatable => stem.toList ++ ['m']
  | _,_ => (lemma c).toList

def ExpectedMember (c : CompanionData) (p : Source) : List Char :=
  match c,p with
  | .quoted stem _ _,.invective => stem.toList ++ ['a','m']
  | .property stem _,.palatable => stem.toList ++ ['m']
  | _,_ => (lemma c).toList

theorem member_ok (c : CompanionData) (p : Source) :
    memberText c p = ExpectedMember c p := by
  cases c <;> cases p <;> try rfl
  rename_i s _ _
  simp only [memberText,ExpectedMember,if_pos ((WordJoins.exactMum.iff_spec _).mpr
    (insertion s).1)]
  rfl

def gradeMark : Phone → Option VerbAlternation.Mark
  | .c (.stop .palatal .nasal) => some .ny
  | .c (.stop .retroflex .nasal) => some .nn
  | .c (.stop .velar .voiceless) => some .k
  | _ => none

def grade (p : Source) : VerbAlternation.Site :=
  let affix : VerbAlternation.Suffix :=
    {cls := .ardha,marks := (Markers.deleted (log p)).filterMap gradeMark,
     text := (Markers.spell (kept p)).toList.map fun z => if z = 'ā' then 'A' else z}
  ⟨['k'],'f',[],affix,['k'] ++ VerbAlternation.vrddhi 'f',false,false⟩

def derivative (x : Frame) (p : Source) :=
  let g := grade p
  let stem := if VerbAlternation.lastRun g then
      String.mk (g.out.map fun z => if z = 'A' then 'ā' else z)
    else Markers.spell x.host
  stem ++ Markers.spell (kept p)

theorem grade_iff (p : Source) : VerbAlternation.Last (grade p) ↔ p ≠ .prior := by
  rw [← VerbAlternation.exactLast.iff_spec]
  cases p <;> decide

theorem derivative_ok (x : Frame) (p : Source) (h : Ready x) :
    derivative x p = if p = .prior then "kṛtvā" else "kāram" := by
  unfold derivative
  rw [h.1]
  cases p <;> rfl

structure Output where
  route : Source
  companion : List Char
  suffix : Suffix
  form : String
  principal : Nat
  deriving DecidableEq

def present (x : Frame) (p : Source) : Output :=
  ⟨p,memberText x.item p,identity p,derivative x p,x.main.id⟩

def generate (x : Frame) := (select x).map (present x)

def Evidence (x : Frame) (o : Output) :=
  Licensed x o.route ∧ o.companion = ExpectedMember x.item o.route ∧
  o.suffix = identity o.route ∧ o.form = (if o.route = .prior then "kṛtvā" else "kāram") ∧
  o.principal = x.main.id

-- connects: Panini.Whole.BhujSuffix | Panini.Certified.VerbAlternation | sound_complete | Realize exactly the contextually licensed paths with their actual first member, marked suffix, graded or ungraded verb and principal event.
theorem sound_complete (x : Frame) (o : Output) : o ∈ generate x ↔ Evidence x o := by
  rw [generate,List.mem_map]
  constructor
  · rintro ⟨p,m,rfl⟩
    have h := (selection x p).mp m
    exact ⟨h,member_ok _ _,rfl,derivative_ok x p h.1,rfl⟩
  · rcases o with ⟨p,c,s,w,n⟩
    rintro ⟨h,hc,hs,hw,hn⟩
    refine ⟨p,(selection x p).mpr h,?_⟩
    simp only [present,Output.mk.injEq]
    exact ⟨True.intro,(member_ok _ _).trans hc.symm,hs.symm,
      (derivative_ok x p h.1).trans hw.symm,hn.symm⟩

theorem disjoint (w : String) (m : OrdinaryWord w) : ¬ ReplyWord w := by
  rcases m with rfl|rfl|rfl|rfl <;> unfold ReplyWord <;> decide

/-- An integrated reading suppresses the general prior-action branch.
Even a resentful reply cannot supply a second path on the 27 adverbs. -/
theorem light_bound (c : CompanionData) (r : Reading) :
    (suppressed c r).length ≤ 1 ∧ .prior ∉ suppressed c r := by
  cases c with
  | adverb w =>
    by_cases h : redundant (useOf r w) adverbs = true
    · have no : ¬ reply (useOf r w) = true := fun k =>
        disjoint w ((manner_iff r w).mp h).1 ((reply_iff r w).mp k).2.1
      simp [suppressed,h,no]
    · simp only [suppressed,if_neg h,List.nil_append]
      split <;> decide
  | _ => simp [suppressed]

/-- All scans are structural on the supplied finite lists. There is
one dispatch and a single comparison at most. Each selected source
is realized once, and the paths have distinct sources. -/
theorem bound (x : Frame) : (generate x).length ≤ 2 ∧ (select x).Nodup := by
  rw [generate,List.length_map]
  unfold select
  by_cases ok : ready x = true
  · rw [if_pos ok]
    cases h : x.link with
    | distinct e =>
      by_cases t : temporal x e = true
      · simp only [if_pos t,competing]
        cases i : x.item with
        | quoted _ n v => cases k : insult x e n v <;> simp [k] <;> decide
        | property s q => cases k : flavour x e s q <;> simp [k] <;> decide
        | adverb => simp
      · simp [t]
    | light r =>
      have l := (light_bound x.item r).1
      refine ⟨Nat.le_trans l (by decide),?_⟩
      cases u : suppressed x.item r with
      | nil => simp [u]
      | cons a tail =>
        rw [u] at l
        cases tail <;> simp_all
  · simp [ok]

/-! ## Witnesses and controls

The first word of the ordinary option is stored in lemma form, e.g.
svādu for the companion of kṛtvā. The first two examples are before
anusvāra. The contrast with a distinct change of posture uses the
same adverb as the light reading.
-/

def firstAct : Event := ⟨10,7,⟨[7,8,9],[(7,8),(7,9)],[],[]⟩,1,2⟩

def cora : Frame :=
  {host := kr,item := .quoted "cor" 8 .utter,link := .distinct firstAct,
   main := ⟨11,7,⟨[7],[],[],[]⟩,4,0⟩,speech := .invective,
   aims := fun a b => if a = 7 ∧ b = 8 then 2 else 1}

def svadu : Frame := {cora with item := .property "svādu" .palatable,speech := .other}

def answer : Reading :=
  {full := 3,reduced := some 3,act := .answer,speaker := 7,turn := 5,
   earlierQuestions := [⟨21,7,4⟩],resentment := [(7,21)]}

def saying (s : String) (r : Reading) : Frame :=
  {svadu with item := .adverb s,link := .light r}

theorem samples :
    generate cora =
      [⟨.invective,"coram".toList,.khamuny,"kāram",11⟩,
       ⟨.prior,"cora".toList,.ktva,"kṛtvā",11⟩] ∧
    generate svadu =
      [⟨.palatable,"svādum".toList,.namul,"kāram",11⟩,
       ⟨.prior,"svādu".toList,.ktva,"kṛtvā",11⟩] ∧
    generate (saying "anyathā" ⟨3,some 3,.other,0,0,[],[]⟩) =
      [⟨.manner,"anyathā".toList,.namul,"kāram",11⟩] ∧
    generate (saying "yathā" answer) = [⟨.response,"yathā".toList,.namul,"kāram",11⟩] ∧
    generate {svadu with item := .adverb "anyathā"} =
      [⟨.prior,"anyathā".toList,.ktva,"kṛtvā",11⟩] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem controls_checked :
    select {cora with item := .quoted "cor" 9 .utter} = [.prior] ∧
    select {cora with item := .quoted "cor" 8 .produce} = [.prior] ∧
    select {cora with speech := .praise} = [.prior] ∧
    select {svadu with item := .property "lavaṇa" .colour} = [.prior] ∧
    select {svadu with link := .distinct {firstAct with duration := 3}} = [] ∧
    select {svadu with link := .distinct {firstAct with agent := 8}} = [] ∧
    select {svadu with link := .distinct {firstAct with id := 11}} = [] ∧
    select {svadu with link := .distinct {firstAct with agent := 8,graph := ⟨[7,8],[],[],[]⟩}} = [] ∧
    select {svadu with host := B008.bhu} = [] ∧
    select (saying "ittham" {answer with reduced := none}) = [] ∧
    select (saying "tathā" {answer with reduced := some 4}) = [] ∧
    select (saying "tathā" {answer with act := .question}) = [] ∧
    select (saying "yathā" {answer with resentment := [(6,21)]}) = [] ∧
    select (saying "yathā" {answer with resentment := [(7,22)]}) = [] ∧
    select (saying "yathā" {answer with speaker := 9,resentment := [(9,21)]}) = [] ∧
    select (saying "yathā" {answer with turn := 4}) = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.FirstKrt
