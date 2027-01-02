import Panini.Certified.ActionNames
import Panini.Certified.PrefixMeanings

/-!
# Early ghañ exceptions and the two continuations in svārtha

This is a comparison of grants on an analyzed dhātu. As in
`Certified.ActionNouns`, its key, current sounds, ordered verbal preverbs
and denotation are supplied together. We use the conventional nonagent
heading of `Certified.ActionNames`. The ordinary comparison here is
nonfeminine, before separate gender rules. It pits 3.3.16–42 against the
ac and ap defaults of 56–58, retaining the lexical identity of ap even
where ac has the same residue. An applicable instruction on initial c
survives independently of any further grounds for ghañ.

A nonempty survey of the subject can displace that comparison by inuṇ.
For the renewed turn reading of śī we follow the Padamañjarī as in
`Derivation.PrefixedActions.renewal`. The feminine reciprocal prescription
is a separate source of candidates. Where both specific action readings
are supplied we return their separate chains, without deciding priority
between 43 and 44. Each chain tests the new meaning and, for añ, the
gender of the intended *result*. The result records the whole affix
history, before phonology, inflection, the further uses of 3.3.113,
lyuṭ, or competition with other lexical prescriptions (including 45–55).

Sources for the comparison and examples are the readings recorded in
`Certified.ActionNouns` at 3.3.16–58, `Certified.ActionNames` at 19–20,
and `Certified.PrefixMeanings` at 5.4.14–15. See also
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.40.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.44.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
-/

namespace Panini.Whole.EventGrants
open Certified ActionNouns

def keep (x : Input) (a : Affix) : Product := ⟨x.preverbs,x.sounds,a⟩
def ask (x : Input) (a : Affix) : Query := ⟨x,keep x a⟩

def actors (x : Input) :=
  agentGrant four (ask x .ghan) || agentGrant lasting (ask x .ghan)

def AgentSense (x : Input) :=
  x.key = "pad" ∨ x.key = "ruj" ∨ x.key = "viś" ∨
    (x.key = "spṛś" ∧ .distress ∈ x.facts) ∨ (x.key = "sṛ" ∧ .durable ∈ x.facts)

theorem actors_iff (x : Input) : actors x = true ↔ Agent x ∧ AgentSense x := by
  simp [actors,exactAgents.iff_spec,exactDurable.iff_spec,FourAgents,LastingAgent,
    AgentSense,Gives,Result,ask,keep,← and_or_left,or_assoc]

def heading (x : Input) :=
  action (ask x .ghan) || ActionNames.nonagentGrant (.grant (ask x .ghan))

theorem heading_iff (x : Input) : heading x = true ↔ Ordinary x := by
  rw [heading,Bool.or_eq_true,exactAction.iff_spec,ActionNames.exactNonagent.iff_spec]
  simp only [Event,ActionNames.NonagentReading,Gives,Result,ask,keep,and_true,
    ← ActionNames.participant_iff]
  cases e : x.meaning with
  | participant r b => cases b <;> simp [Ordinary,ActionNames.participant,e]
  | _ => simp [Ordinary,ActionNames.participant,e]

/-! ## The actual rival of ghañ

In particular nis-ci is a lexical ap case even though the last vowel
would otherwise yield ac. The measure rule will see this very rival. -/

def background (x : Input) : Affix :=
  if select specialApTest [.ap] (ask x .ap) || select apEnding [.ap] (ask x .ap) then .ap
  else if select acEnding [.ac] (ask x .ac) then .ac
  else .ghan

def TakesAp (x : Input) :=
  x.key = "grah" ∨ x.key = "vṛṅ" ∨ x.key = "vṛñ" ∨ x.key = "dṛṅ" ∨ x.key = "gam" ∨
    (x.key = "ci" ∧ With x .nis) ∨ Ends x 'ṝ' ∨ Ends x 'u' ∨ Ends x 'ū'

def TakesAc (x : Input) := Ends x 'i' ∨ Ends x 'ī'

def Rival (x : Input) (a : Affix) :=
  (TakesAp x ∧ a = .ap) ∨
  (¬ TakesAp x ∧ TakesAc x ∧ a = .ac) ∨
  (¬ TakesAp x ∧ ¬ TakesAc x ∧ a = .ghan)

theorem background_iff (x : Input) (a : Affix) (h : Ordinary x) :
    Rival x a ↔ a = background x := by
  have p : (select specialApTest [.ap] (ask x .ap) ||
      select apEnding [.ap] (ask x .ap)) = true ↔ TakesAp x := by
    simp [exactSpecialAp.iff_spec,exactAp.iff_spec,SpecialApReading,ApReading,
      TakesAp,ask,Gives,Result,keep,h,or_assoc]
  have c : select acEnding [.ac] (ask x .ac) = true ↔ TakesAc x := by
    simp [exactAc.iff_spec,AcReading,TakesAc,ask,Gives,Result,keep,h]
  by_cases hp : TakesAp x <;> by_cases hc : TakesAc x <;>
    simp [Rival,background,p,c,hp,hc]

/-! The exception tests are made with the same entire base, even at
an inner preverb in a longer stack. The two vi-stṝñ grounds can overlap. -/

def verbs (x : Input) :=
  let q := ask x .ghan
  select studyTest [.ghan] q || select prefixedSoundTest [.ghan] q ||
  select togetherTest [.ghan] q || select withoutPrefixTest [.ghan] q ||
  select apartTest [.ghan] q || select leadingTest [.ghan] q ||
  select forwardTest [.ghan] q || select purifyOrCutTest [.ghan] q ||
  select soundOrSwallowTest [.ghan] q || select scatterTest [.ghan] q

def Lexical (x : Input) :=
  x.key = "iṅ" ∨ (x.key = "ru" ∧ x.preverbs ≠ []) ∨
  (With x .sam ∧ (x.key = "yu" ∨ x.key = "dru" ∨ x.key = "du")) ∨
  (x.preverbs = [] ∧ (x.key = "śri" ∨ x.key = "nī" ∨ x.key = "bhū")) ∨
  ((x.key = "kṣu" ∨ x.key = "śru") ∧ With x .vi) ∨
  (x.key = "nī" ∧ (With x .ava ∨ With x .ud)) ∨
  (With x .pra ∧ (x.key = "dru" ∨ x.key = "stu" ∨ x.key = "sru")) ∨
  ((x.key = "pūṅ" ∨ x.key = "pūñ") ∧ With x .nis) ∨
  (x.key = "lūñ" ∧ With x .abhi) ∨
  ((x.key = "gṝ.sound" ∨ x.key = "gṝ.swallow") ∧ (With x .ud ∨ With x .ni)) ∨
  (x.key = "kṝ.scatter" ∧ (With x .ud ∨ With x .ni) ∧ .grain ∈ x.facts)

theorem verbs_iff (x : Input) (h : Ordinary x) : verbs x = true ↔ Lexical x := by
  simp only [verbs,Bool.or_eq_true,exactStudy.iff_spec,exactPrefixedSound.iff_spec,
    exactTogether.iff_spec,exactWithoutPrefix.iff_spec,exactApart.iff_spec,
    exactLeading.iff_spec,exactForward.iff_spec,exactPurifyOrCut.iff_spec,
    exactSoundOrSwallow.iff_spec,exactScatter.iff_spec]
  simp only [StudyReading,PrefixedSoundReading,TogetherReading,WithoutPrefixReading,
    ApartReading,LeadingReading,ForwardReading,PurifyOrCutReading,SoundOrSwallowReading,
    ScatterReading,ask,keep,Gives,Result,h,true_and,and_true,Lexical,or_assoc]

def senses (x : Input) :=
  let q := ask x .ghan
  select praiseTest [.ghan] q || select spreadTest [.ghan] q ||
  select extentTest [.ghan] q || select metreTest [.ghan] q ||
  select liftTest [.ghan] q || select fistTest [.ghan] q ||
  select orderedPairsTest [.ghan] q || select sequenceTest [.ghan] q ||
  select gatherTest [.ghan] q

def Context (x : Input) :=
  (x.key = "stu" ∧ With x .sam ∧ .sacrifice ∈ x.facts) ∨
  (x.key = "stṝñ" ∧ With x .pra ∧ .sacrifice ∉ x.facts) ∨
  (x.key = "stṝñ" ∧ With x .vi ∧ .extensive ∈ x.facts ∧ .speech ∉ x.facts) ∨
  (x.key = "stṝñ" ∧ With x .vi ∧ .metre ∈ x.facts ∧ .constituent ∈ x.facts) ∨
  (x.key = "grah" ∧ With x .ud) ∨
  (x.key = "grah" ∧ With x .sam ∧ .clenchedFingers ∈ x.facts) ∨
  (x.key = "nī" ∧ With x .pari ∧ .game ∈ x.facts ∧
    (.dice ∈ x.facts ∨ .diceLike ∈ x.facts)) ∨
  (x.key = "iṇ" ∧ With x .ni ∧ .prescribed ∈ x.facts ∧ .accomplished ∈ x.facts) ∨
  (x.key = "iṇ" ∧ With x .pari ∧ .turn ∈ x.facts ∧ .skipped ∉ x.facts) ∨
  (x.key = "ci" ∧ .nearby ∈ x.facts ∧ .theft ∉ x.facts)

theorem senses_iff (x : Input) (h : Ordinary x) : senses x = true ↔ Context x := by
  simp only [senses,Bool.or_eq_true,exactPraise.iff_spec,exactSpread.iff_spec,
    exactExtent.iff_spec,exactMetre.iff_spec,exactLift.iff_spec,exactFist.iff_spec,
    exactOrderedPairs.iff_spec,exactSequence.iff_spec,exactGather.iff_spec]
  simp only [PraiseReading,SpreadReading,ExtentReading,MetreReading,LiftReading,FistReading,
    OrderedPairsReading,SequenceReading,GatherReading,ask,keep,Gives,Result,h,
    true_and,and_true,Context,or_assoc]

def renew (x : Input) := select sleepTest [.ghan] (ask x .ghan)

def Turn (x : Input) :=
  x.key = "śī" ∧ (With x .vi ∨ With x .upa) ∧ .turn ∈ x.facts

theorem renew_iff (x : Input) : renew x = true ↔ Ordinary x ∧ Turn x := by
  simp [renew,exactSleep.iff_spec,SleepReading,Turn,ask,keep,Gives,Result]

def force (x : Input) (a : Affix) :=
  ActionNames.quantify ⟨ask x .ghan,.ordinary a⟩ || verbs x || senses x || renew x

def Override (x : Input) (a : Affix) :=
  ((a = .ac ∨ a = .ap) ∧ (.measure ∈ x.facts ∨ .count ∈ x.facts)) ∨
    Lexical x ∨ Context x ∨ Turn x

theorem force_iff (x : Input) (a : Affix) (h : Ordinary x) :
    force x a = true ↔ Override x a := by
  simp only [force,Bool.or_eq_true,ActionNames.exactMeasure.iff_spec,
    verbs_iff x h,senses_iff x h,renew_iff]
  simp [ActionNames.Measure,ask,keep,Gives,Result,Override,h,or_assoc]

/-! ## Special realization of ci

A substitution witness includes every sound after the initial c.
The use of the complete tail matters even if another c occurs later. -/

def shifted (x : Input) : Product := ⟨x.preverbs,firstK x,.ghan⟩

def shift (x : Input) :=
  collect heap ⟨x,shifted x⟩ || collect community ⟨x,shifted x⟩

def Collective (x : Input) :=
  .dwelling ∈ x.facts ∨ .piledObject ∈ x.facts ∨ .body ∈ x.facts ∨
  .assemblingHeap ∈ x.facts ∨
  (.group ∈ x.facts ∧ .animate ∈ x.facts ∧ .orderedAboveBelow ∉ x.facts)

def Substitution (x : Input) (p : Product) :=
  x.key = "ci" ∧ Collective x ∧
  ∃ tail, x.sounds.toList = 'c' :: tail ∧ p = ⟨x.preverbs,String.mk ('k' :: tail),.ghan⟩

theorem shift_iff (x : Input) (p : Product) (h : Ordinary x) :
    shift x = true ∧ p = shifted x ↔ Substitution x p := by
  have step : shift x = true ↔
      x.key = "ci" ∧ Collective x ∧ Changed ⟨x,shifted x⟩ := by
    simp only [shift,Bool.or_eq_true,exactHeap.iff_spec,exactCommunity.iff_spec,
      HeapReading,CommunityReading,h,true_and,Collective]
    by_cases k : x.key = "ci" <;> by_cases c : Changed ⟨x,shifted x⟩ <;>
      simp only [k,c,false_and,true_and,and_true,and_false,or_self,or_assoc]
  rw [step]
  constructor
  · rintro ⟨⟨key,k,cs,e,_,s,_⟩,rfl⟩
    exact ⟨key,k,cs,e,congrArg (fun b => Product.mk x.preverbs b .ghan) s⟩
  · rintro ⟨key,k,cs,e,rfl⟩
    have s : firstK x = String.mk ('k' :: cs) := congrArg String.mk (tailPreserved x cs e)
    exact ⟨⟨key,k,cs,e,rfl,s,rfl⟩,congrArg (fun b => Product.mk x.preverbs b .ghan) s.symm⟩

def ordinaryForm (x : Input) : Product :=
  if shift x then shifted x
  else
    let a := background x
    keep x (if force x a then .ghan else a)

def OrdinaryForm (x : Input) (p : Product) :=
  Substitution x p ∨
  ((¬ ∃ y, Substitution x y) ∧ ∃ a, Rival x a ∧
    ((Override x a ∧ p = keep x .ghan) ∨ (¬ Override x a ∧ p = keep x a)))

theorem ordinary_iff (x : Input) (p : Product) (h : Ordinary x) :
    p = ordinaryForm x ↔ OrdinaryForm x p := by
  simp only [OrdinaryForm,← shift_iff x _ h,background_iff x _ h,exists_eq_right,
    exists_eq_left,ordinaryForm]
  by_cases s : shift x = true <;> by_cases g : Override x (background x) <;> simp [s,g,force_iff x (background x) h]

/-! ## Actions in an episode

The directed acts, the inventory of relevant parts, and which parts
are reached belong to one analysis. A loop is no evidence of mutual
performance and the empty survey gives no licence for pervasion. -/

structure Episode where
  x : Input
  acts : List (Nat × Nat) := []
  parts : List Nat := []
  reached : List Nat := []
  senseId : Nat := 0

def reciprocates (d : Episode) := exchange ⟨ask d.x .nac,d.acts⟩
def pervades (d : Episode) := full ⟨ask d.x .inun,d.parts,d.reached⟩

def Mutual (d : Episode) :=
  (∃ i j, (i,j) ∈ d.acts ∧ i ≠ j ∧ (j,i) ∈ d.acts) ∧
  d.x.meaning = .action ∧ .feminine ∈ d.x.facts

def Throughout (d : Episode) :=
  d.parts ≠ [] ∧ (∀ i ∈ d.parts, i ∈ d.reached) ∧ d.x.meaning = .action

theorem mutual_iff (d : Episode) : reciprocates d = true ↔ Mutual d := by
  simp [reciprocates,exactExchange.iff_spec,Reciprocal,ask,Gives,Result,keep,Mutual]

theorem pervades_iff (d : Episode) : pervades d = true ↔ Throughout d := by
  simp [pervades,exactPervasion.iff_spec,Pervasion,ask,Gives,Result,keep,Throughout]

def primary (d : Episode) : List Product :=
  let x := d.x
  (if reciprocates d then [keep x .nac] else []) ++
  (if pervades d && !renew x then [keep x .inun]
   else if has x .feminine then []
   else if actors x then [keep x .ghan]
   else if heading x then [ordinaryForm x] else [])

def Licensed (d : Episode) (p : Product) :=
  (Mutual d ∧ p = keep d.x .nac) ∨
  (Throughout d ∧ ¬ Turn d.x ∧ p = keep d.x .inun) ∨
  (.feminine ∉ d.x.facts ∧
    ((Agent d.x ∧ AgentSense d.x ∧ p = keep d.x .ghan) ∨
     (Ordinary d.x ∧ (Throughout d → Turn d.x) ∧ OrdinaryForm d.x p)))

private theorem agent_disjoint (x : Input) (h : Agent x) : ¬ Ordinary x := by
  obtain ⟨b,e⟩ := h
  simp [Ordinary,e]

private theorem total_ordinary (d : Episode) (h : Throughout d) : Ordinary d.x :=
  Or.inl h.2.2

theorem primary_iff (d : Episode) (p : Product) :
    p ∈ primary d ↔ Licensed d p := by
  have m : p ∈ (if reciprocates d then [keep d.x .nac] else []) ↔
      Mutual d ∧ p = keep d.x .nac := by
    by_cases e : Mutual d <;> simp [mutual_iff,e]
  simp only [primary,List.mem_append,m,Licensed]
  apply or_congr_right
  have veto : (pervades d && !renew d.x) = true ↔ Throughout d ∧ ¬ Turn d.x := by
    by_cases e : Throughout d
    · simp [pervades_iff,e,← Bool.not_eq_true,renew_iff,total_ordinary d e]
    · simp [pervades_iff,e]
  by_cases a : Agent d.x ∧ AgentSense d.x
  · have n := agent_disjoint _ a.1
    have u : ¬ Throughout d := fun t => n (total_ordinary d t)
    by_cases f : .feminine ∈ d.x.facts <;>
      simp [veto,has,f,actors_iff,n,u,a.1,a.2]
  by_cases t : Throughout d ∧ ¬ Turn d.x
  · simp [veto,t.1,t.2,a,← and_assoc]
  have u : Throughout d → Turn d.x := fun e => Classical.byContradiction fun k => t ⟨e,k⟩
  have impossible : ¬ (Agent d.x ∧ AgentSense d.x ∧ p = keep d.x .ghan) :=
    fun h => a ⟨h.1,h.2.1⟩
  have noFull : ¬ (Throughout d ∧ ¬ Turn d.x ∧ p = keep d.x .inun) :=
    fun h => t ⟨h.1,h.2.1⟩
  simp only [veto,t,if_false,impossible,noFull,false_or,iff_true_intro u,true_and,actors_iff,a]
  by_cases f : .feminine ∈ d.x.facts
  · simp [has,f]
  by_cases h : Ordinary d.x
  · simp [has,f,h,heading_iff,ordinary_iff _ _ h]
  · simp [has,f,h,heading_iff]

/-! ## Passing the outermost kṛt to the next prescription

The three candidate edits are tested against the actual history.
An unchanged member is a result only for the other kṛts. A failed
svārtha test cannot be repaired by silently omitting the taddhita. -/

open PrefixMeanings (Edit)

structure Target where
  senseId : Nat := 0
  feminine : Bool := false

def origin : Affix → PrefixMeanings.Origin
  | .nac => .nac
  | .inun => .inun
  | _ => .other

def request (d : Episode) (t : Target) (p : Product) (e : Edit) : PrefixMeanings.Nominal :=
  { word := .other, sense := .other, output := e, origin := origin p.affix,
    sourceId := d.senseId, resultId := t.senseId, feminine := t.feminine }

def allowed (d : Episode) (t : Target) (p : Product) (e : Edit) :=
  let q := request d t p e
  PrefixMeanings.nac q || PrefixMeanings.inun q ||
  (q.origin == .other && e == .plain && q.sourceId == q.resultId &&
    q.feminine == has d.x .feminine)

def extensions (d : Episode) (t : Target) (p : Product) : List Edit :=
  [Edit.plain, .append .aNy, .append .aN].filter (allowed d t p)

def Continuation (d : Episode) (t : Target) (p : Product) (e : Edit) :=
  t.senseId = d.senseId ∧
  ((p.affix = .nac ∧ t.feminine = true ∧ e = .append .aNy) ∨
   (p.affix = .inun ∧ e = .append .aN) ∨
   (p.affix ≠ .nac ∧ p.affix ≠ .inun ∧
     (t.feminine = true ↔ .feminine ∈ d.x.facts) ∧ e = .plain))

theorem extensions_iff (d : Episode) (t : Target) (p : Product) (e : Edit) :
    e ∈ extensions d t p ↔ Continuation d t p e := by
  have f : t.feminine = has d.x .feminine ↔ (t.feminine = true ↔ .feminine ∈ d.x.facts) := by
    rw [Bool.eq_iff_iff]
    simp [has]
  have check : allowed d t p e = true ↔ Continuation d t p e := by
    simp only [allowed,Bool.or_eq_true,PrefixMeanings.exactNac.iff_spec,
      PrefixMeanings.exactInun.iff_spec,PrefixMeanings.nacSpec,PrefixMeanings.inunSpec,
      PrefixMeanings.self,request,Bool.and_eq_true,beq_iff_eq,f,Continuation]
    cases p.affix <;> simp [origin,eq_comm (a := d.senseId),and_comm,and_left_comm,and_assoc]
  rw [extensions,List.mem_filter,check]
  refine and_iff_right_of_imp ?_
  rintro ⟨_,(⟨_,_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,_,_,rfl⟩)⟩ <;> simp

def derive (d : Episode) (t : Target) : List (Product × Edit) :=
  (primary d).flatMap fun p => (extensions d t p).map (Prod.mk p)

-- connects: Panini.Certified.ActionNouns | Panini.Certified.PrefixMeanings | sound_complete | The winning suffix passes its identity to the obligatory secondary grant, including the distinct result-gender condition on añ.
theorem sound_complete (d : Episode) (t : Target) (p : Product) (e : Edit) :
    (p,e) ∈ derive d t ↔ Licensed d p ∧ Continuation d t p e := by
  simp [derive,List.mem_flatMap,List.mem_map,primary_iff,extensions_iff]

/-! ## Inversion and progress -/

private theorem regular_ending {x : Input} {p : Product} (h : OrdinaryForm x p) :
    p.affix ≠ .nac ∧ p.affix ≠ .inun := by
  rcases h with ⟨_,_,_,_,rfl⟩ | ⟨_,a,rival,step⟩
  · simp
  rcases step with ⟨_,rfl⟩ | ⟨_,rfl⟩
  · simp [keep]
  rcases rival with ⟨_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> simp [keep]

theorem origins {d : Episode} {p : Product} (h : Licensed d p) :
    (p.affix = .nac → Mutual d ∧ p = keep d.x .nac) ∧
    (p.affix = .inun → Throughout d ∧ ¬ Turn d.x ∧ p = keep d.x .inun) := by
  rcases h with ⟨m,rfl⟩ | ⟨v,u,rfl⟩ | ⟨_,⟨_,_,rfl⟩ | ⟨_,_,o⟩⟩
  · exact ⟨fun _ => ⟨m,rfl⟩,by simp [keep]⟩
  · exact ⟨by simp [keep],fun _ => ⟨v,u,rfl⟩⟩
  · simp [keep]
  · exact ⟨fun a => False.elim ((regular_ending o).1 a),
      fun a => False.elim ((regular_ending o).2 a)⟩

theorem recover (d : Episode) (t : Target) (p : Product) :
    ((p,.append .aNy) ∈ derive d t ↔
      t.senseId = d.senseId ∧ t.feminine = true ∧ Mutual d ∧ p = keep d.x .nac) ∧
    ((p,.append .aN) ∈ derive d t ↔
      t.senseId = d.senseId ∧ Throughout d ∧ ¬ Turn d.x ∧ p = keep d.x .inun) := by
  simp only [sound_complete,Continuation]
  constructor
  · constructor
    · rintro ⟨h,i,⟨a,f,_⟩ | ⟨_,e⟩ | ⟨_,_,_,e⟩⟩
      · exact ⟨i,f,(origins h).1 a⟩
      · cases e
      · cases e
    · rintro ⟨i,f,m,rfl⟩
      exact ⟨.inl ⟨m,rfl⟩,i,.inl ⟨rfl,f,trivial⟩⟩
  · constructor
    · rintro ⟨h,i,⟨_,_,e⟩ | ⟨a,_⟩ | ⟨_,_,_,e⟩⟩
      · cases e
      · exact ⟨i,(origins h).2 a⟩
      · cases e
    · rintro ⟨i,v,u,rfl⟩
      exact ⟨.inr (.inl ⟨v,u,rfl⟩),i,.inr (.inl ⟨rfl,trivial⟩)⟩

def preserved (d : Episode) : Target := ⟨d.senseId,has d.x .feminine⟩

/-- Every individual primary result continues under unchanged meaning
and gender, even if the episode supports two different readings. -/
theorem progress (d : Episode) (p : Product) :
    p ∈ primary d ↔ ∃ e, (p,e) ∈ derive d (preserved d) := by
  simp only [primary_iff,sound_complete]
  constructor
  · intro h
    by_cases n : p.affix = .nac
    · have f := ((origins h).1 n).1.2.2
      exact ⟨.append .aNy,h,rfl,.inl ⟨n,by simp [preserved,has,f],rfl⟩⟩
    by_cases i : p.affix = .inun
    · exact ⟨.append .aN,h,rfl,.inr (.inl ⟨i,rfl⟩)⟩
    exact ⟨.plain,h,rfl,.inr (.inr ⟨n,i,by simp [preserved,has],rfl⟩)⟩
  · exact fun ⟨_,h,_⟩ => h

/-- A changed host can only have come from the ci prescription.
Neither preverb material nor the tail can be reconstructed differently. -/
theorem host_inverse {d : Episode} {t : Target} {p : Product} {e : Edit}
    (out : (p,e) ∈ derive d t) (change : p.host ≠ d.x.sounds) :
    Substitution d.x p ∧ e = .plain := by
  obtain ⟨l,_,c⟩ := (sound_complete _ _ _ _).mp out
  rcases l with ⟨_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,⟨_,_,rfl⟩ | ⟨_,_,o⟩⟩
  · exact (change rfl).elim
  · exact (change rfl).elim
  · exact (change rfl).elim
  · obtain ⟨n,i⟩ := regular_ending o
    have plain : e = .plain := by
      rcases c with ⟨a,_⟩ | ⟨a,_⟩ | ⟨_,_,_,eq⟩
      · exact (n a).elim
      · exact (i a).elim
      · exact eq
    rcases o with sub | ⟨_,_,_,⟨_,rfl⟩ | ⟨_,rfl⟩⟩
    · exact ⟨sub,plain⟩
    · exact (change rfl).elim
    · exact (change rfl).elim

/-! ## Controls

The lexical contrasts follow the corresponding local witnesses in
`Certified.ActionNouns`. The final joint episode tests overlapping
evidence in the model. It is not an attestation claim. -/

private def results (x : Input) : List Affix :=
  let d : Episode := {x}
  (derive d (preserved d)).map fun z => z.1.affix

private def pair (key : String) (ps : List Preverb) (facts : List Feature := [])
    (meaning : Meaning := .action) : Input :=
  {key,sounds := key,preverbs := ps,meaning,facts}

private def marked (key sounds : String) (ps : List Preverb) (facts : List Feature := []) :
    Input := {key,sounds,preverbs := ps,facts}

/-- A distress reading opens the spṛś agent path. Naming alone does
not supply it. The study root has the same sounds as the going root. -/
example :
    results (pair "spṛś" [] [.distress] (.participant .agent false)) = [.ghan] ∧
    results (pair "spṛś" [] [] (.participant .agent true)) = [] ∧
    results (pair "pac" []) = [.ghan] ∧
    results {marked "iṅ" "i" [.upa,.adhi] with meaning := .participant .source true} = [.ghan] ∧
    results {marked "iṅ" "i" [.upa,.adhi] with meaning := .participant .source false} = [] ∧
    results (marked "iṇ" "i" [.upa,.adhi]) = [.ac] := by decide

/-- The last preverb governs. Preserve the entire stack in the product. -/
example :
    derive {x := pair "dru" [.vi,.sam]} {} = [(⟨[.vi,.sam],"dru",.ghan⟩,.plain)] ∧
    results (pair "dru" [.sam,.vi]) = [.ap] ∧
    results (pair "dru" [.pra]) = [.ghan] ∧
    results (pair "ru" []) = [.ap] ∧
    results (pair "ru" [.upa]) = [.ghan] := by decide

example :
    results (marked "pūñ" "pū" [.nis]) = [.ghan] ∧
    results (marked "lūñ" "lū" [.nis]) = [.ap] ∧
    results (marked "lūñ" "lū" [.abhi]) = [.ghan] ∧
    results (marked "gṝ.swallow" "gṝ" [.ni]) = [.ghan] ∧
    results (marked "gṝ.sound" "gṝ" [.ud]) = [.ghan] ∧
    results (marked "kṝ.scatter" "kṝ" [.ud] [.grain]) = [.ghan] ∧
    results (marked "kṝ.harm" "kṝ" [.ud] [.grain]) = [.ap] := by decide

/-- Sacrifice has opposite effects on the two roots. Speech invalidates
the breadth ground for vi-stṝñ but leaves metrical composition available. -/
example :
    results (pair "stu" [.sam] [.sacrifice] (.participant .locus true)) = [.ghan] ∧
    results (pair "stu" [.sam]) = [.ap] ∧
    results (marked "stṝñ" "stṝ" [.pra] [.sacrifice]) = [.ap] ∧
    results (marked "stṝñ" "stṝ" [.pra]) = [.ghan] ∧
    results (marked "stṝñ" "stṝ" [.vi] [.extensive]) = [.ghan] ∧
    results (marked "stṝñ" "stṝ" [.vi] [.extensive,.speech]) = [.ap] ∧
    results (marked "stṝñ" "stṝ" [.vi] [.extensive,.speech,.metre,.constituent]) =
      [.ghan] := by decide

/-- Both lexical ap prescriptions can be displaced. For ci, neither
measurement nor taking by hand alone produces the initial substitution. -/
example :
    results (pair "grah" [.ud]) = [.ghan] ∧
    results (pair "grah" [.sam] [.grain]) = [.ap] ∧
    results (pair "grah" [.sam] [.clenchedFingers]) = [.ghan] ∧
    results (pair "ci" [.nis] [.nearby,.theft]) = [.ap] ∧
    derive {x := pair "ci" [.nis] [.nearby]} {} = [(⟨[.nis],"ci",.ghan⟩,.plain)] ∧
    derive {x := pair "ci" [.nis] [.count]} {} = [(⟨[.nis],"ci",.ghan⟩,.plain)] := by decide

example :
    derive {x := marked "ci" "ceci" [.ni] [.dwelling]} {} =
      [(⟨[.ni],"keci",.ghan⟩,.plain)] ∧
    derive {x := pair "ci" [.ni] [.group,.animate] (.participant .object true)} {} =
      [(⟨[.ni],"ki",.ghan⟩,.plain)] ∧
    derive {x := pair "ci" [.ni] [.group,.animate,.orderedAboveBelow]} {} =
      [(⟨[.ni],"ci",.ac⟩,.plain)] := by decide

private def roar : Episode :=
  {x := pair "ru" [.sam],parts := [0,1],reached := [1,0]}

example :
    derive roar {} = [(⟨[.sam],"ru",.inun⟩,.append .aN)] ∧
    derive roar {senseId := 1} = [] ∧
    derive {roar with reached := [1]} {} = [(⟨[.sam],"ru",.ghan⟩,.plain)] ∧
    derive {roar with x := pair "śī" [.upa] [.turn]} {} =
      [(⟨[.upa],"śī",.ghan⟩,.plain)] := by decide

private def calls : Episode :=
  {x := pair "kruś" [.vi,.ava] [.feminine],acts := [(1,2),(2,1)]}

example :
    derive calls {feminine := true} = [(⟨[.vi,.ava],"kruś",.nac⟩,.append .aNy)] ∧
    derive calls {} = [] ∧
    derive {calls with acts := [(1,1),(1,2),(2,3)]} {feminine := true} = [] ∧
    derive {calls with parts := [0,1],reached := [1,0]} {feminine := true} =
      [(⟨[.vi,.ava],"kruś",.nac⟩,.append .aNy),
       (⟨[.vi,.ava],"kruś",.inun⟩,.append .aN)] := by decide

end Panini.Whole.EventGrants
