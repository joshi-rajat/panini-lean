import Panini.Certified.Tense
import Panini.Certified.Absolutives
import Panini.Derivation.PastAgents
import Panini.Whole.Instigation
import Panini.Whole.WeakStem
import Panini.Whole.Alternating

/-!
# When the former kingmaker is the agent of a second action

Kāśikā 3.2.95 gives rājayudhvā and rājakṛtvā. Nyāsa identifies the
fighter as the person prompted by the agent. For kṛ take the king as
the intended result (Bālamanoramā). At 96 saha is indeclinable, with
no object test. The examples are sahayudhvā and sahakṛtvā. For yudh
with saha we restrict to the Laghu's causative paraphrase. In both
uses the sense is implicit, with no overt ṇic. Only the making and
prompting readings are modelled.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.95.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.96.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.49.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.55.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.67.htm

PastAgents.paired_exact uses a supplied causation bit and ends at su.
Here the support is checked against a goal ranking or a directed
inducement of the very fighter. Kvanip expresses that past agent.
Reusing this agent in a *different*, unexpressed role occurrence
licenses the instrumental. Its three numbers are predictions. WeakStem
and An are used only at the outer edge of a completed nominal base.
The t supplied before van in kṛ is essential to the singular. It
creates the v-final cluster that bars loss of a, and intervenes between
ṛ and n. In yudh the final dh already supplies the first consonant.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.18.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.71.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.18.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.134.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.137.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.7.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.2.htm

Ordinary masculine, no preverb, one supplied compound-ready first
member per analysis. The list of possible dependents encodes alternative
analyses of this event, never two simultaneous first members. Supplied
facts are lexical identity, event times, participant graphs, goals,
inducements, reference and cardinality. No inference of motives, other
causatives, internal compound sandhi, other kṛts, special case overrides,
accent, addresses or external sandhi. PastKrt's soma and the jan studies
are disjoint. Two acyclic passes scan finite evidence and at most two
support alternatives. Each accepted stem has a unique continuation.
-/

namespace Panini.Whole.RoyalPast

open Batch Certified Derivation Integration
open B063 (Count)
open PastAgents (Action)

inductive Support where
  | royal | joint
  deriving DecidableEq

structure Scene where
  act : Action
  time : Tense.Calendar
  event : Nat
  actor : Nat
  participant : Nat
  earlier : B015.Scene
  ranking : Nat → Relations.Scale
  links : List (Nat × Designations.Head) := []
  incentives : List (Nat × Nat) := []
  parses : List (Nat × Tense.Noun × Option Nat)
  denotes : Absolutives.Denoted := .agent
  main : Nat
  later : B015.Scene
  marks : List CaseAssignment.Expression := []
  count : Nat

def aim (x : Scene) : Relations.Aim :=
  ⟨⟨x.earlier,x.participant,[.karman]⟩,x.actor,x.ranking⟩

def inducement (x : Scene) : Instigation.Event :=
  ⟨{ token := x.event, prior := x.earlier, person := x.participant },
    x.actor,x.links,x.incentives⟩

/-- The semantic instigator test is used without attaching ṇic. -/
def prompts (x : Scene) := Instigation.agent.proposes (inducement x) .agent

def Prompted (x : Scene) :=
  Relations.Principal x.earlier x.participant ∧ x.actor ≠ x.participant ∧
  (x.actor,x.participant) ∈ x.incentives ∧
  (x.actor,Designations.Head.action x.event) ∈ x.links ∧
  (x.participant,Designations.Head.action x.event) ∈ x.links

theorem prompts_iff (x : Scene) : prompts x = true ↔ Prompted x := by
  rw [prompts,Instigation.agent.correct]
  change (_ ∧ Instigation.Relates (inducement x) ∧
    CaseAssignment.Role.agent = .agent) ↔ _
  simp only [eq_self_iff_true,and_true]
  rfl

def acted (x : Scene) :=
  match x.act with
  | .make => Relations.agentRun ⟨x.earlier,x.actor,[.kartr]⟩
  | .fight => prompts x

def royalObject (x : Scene) :=
  match x.act with
  | .make => x.actor != x.participant && Relations.wanted (aim x)
  | .fight => prompts x

def People (x : Scene) (u : Support) :=
  match x.act,u with
  | .make,.royal =>
    x.actor ≠ x.participant ∧ Relations.Principal x.earlier x.actor ∧
    Relations.Maximal (aim x).target (x.ranking x.actor)
  | .make,.joint => Relations.Principal x.earlier x.actor
  | .fight,_ => Prompted x

def Linked (x : Scene) : Support → Prop
  | .royal => (x.event,Tense.Noun.rajan,some x.participant) ∈ x.parses
  | .joint => (x.event,Tense.Noun.saha,none) ∈ x.parses

def terms (x : Scene) : Support → List Tense.Companion
  | .royal => if x.parses.contains (x.event,.rajan,some x.participant) then
      [⟨.rajan,.other,royalObject x,false⟩] else []
  | .joint => if x.parses.contains (x.event,.saha,none) then
      [⟨.saha,.other,false,false⟩] else []

def query (x : Scene) (u : Support) : Tense.Compound :=
  { time := x.time, result := .give .kvanip, terms := terms x u,
    root := match x.act with | .make => .krn | .fight => .yudh }

def offer (x : Scene) : Support → Bool
  | .royal => Tense.king (query x .royal)
  | .joint => Tense.together (query x .joint) && acted x

def grant (x : Scene) (u : Support) :=
  offer x u && Absolutives.fills {affix := .otherKrt 0, result := x.denotes, past := true}

def Reading (x : Scene) (u : Support) :=
  Linked x u ∧ People x u ∧ Tense.Past x.time ∧ x.denotes = .agent

theorem people_iff (x : Scene) :
    (royalObject x = true ↔ People x .royal) ∧ (acted x = true ↔ People x .joint) := by
  cases h : x.act <;>
    simp [royalObject,acted,People,h,prompts_iff,Relations.exactGoal.iff_spec,
      Relations.wantedSpec,Relations.exactAgent.iff_spec,Relations.agentSpec,aim]

-- connects: Panini.Whole.Instigation | Panini.Certified.Tense | grant_iff | In the royal yudh analysis the participant of the support must be the same independent fighter induced by the past agent.
-- connects: Panini.Certified.Relations | Panini.Certified.Tense | grant_iff | A lower-ranked result of making cannot license the king object, while saha requires no maximal result.
theorem grant_iff (x : Scene) (u : Support) : grant x u = true ↔ Reading x u := by
  rw [grant,Bool.and_eq_true,Absolutives.exactDefault.iff_spec]
  have law (v : Support) : Tense.KvanipLaw (query x v) ↔ Tense.Past x.time := by
    cases h : x.act <;> simp [Tense.KvanipLaw,query,h]
  have core : offer x u = true ↔ Linked x u ∧ People x u ∧ Tense.Past x.time := by
    cases u with
    | royal =>
      rw [offer,Tense.exactKing.iff_spec,Tense.KingLaw,law]
      by_cases h : (x.event,Tense.Noun.rajan,some x.participant) ∈ x.parses <;>
        simp [Linked,query,terms,h,(people_iff x).1,and_assoc]
    | joint =>
      rw [offer,Bool.and_eq_true,Tense.exactTogether.iff_spec,Tense.TogetherLaw,law]
      by_cases h : (x.event,Tense.Noun.saha,none) ∈ x.parses <;>
        simp [Linked,query,terms,h,(people_iff x).2,and_comm]
  simp [core,Reading,Absolutives.FillsSpec,Absolutives.Krt,and_assoc]

def outer (x : Scene) : CaseAssignment.Argument :=
  ⟨⟨x.main,x.actor,.agent⟩,x.marks⟩

/-- The new kṛt itself counts as prior expression of the past agent.
It must not suppress a distinct predicate's agent with the same ID. -/
def marked (x : Scene) : CaseAssignment.Argument :=
  {outer x with marks := ⟨⟨x.event,x.actor,.agent⟩,some .krt⟩ :: x.marks}

def eligible (x : Scene) (n : Count) :=
  Relations.agentRun ⟨x.later,x.actor,[.kartr]⟩ &&
  CaseAssignment.assign [.agent,.instrument] .instr
    ⟨marked x,n,.instr,Nominal.notationOf (Nominal.recorded .instr n)⟩

def External (x : Scene) :=
  Relations.Principal x.later x.actor ∧ x.event ≠ x.main ∧
    CaseAssignment.Unexpressed (outer x)

-- connects: Panini.Certified.CaseAssignment | Panini.Whole.Attachment | external_iff | A fresh unexpressed agent occurrence permits the numbered instrumental, with the past role already expressed by kvanip.
theorem external_iff (x : Scene) (n : Count) : eligible x n = true ↔ External x := by
  simp [eligible,Relations.exactAgent.iff_spec,Relations.agentSpec,
    CaseAssignment.exactMeans.iff_spec,CaseAssignment.meansSpec,CaseAssignment.Reads,
    B063.readSupIff,(Nominal.recitations .instr n).2.1,External,marked,
    CaseAssignment.Unexpressed,outer]

def accepts (x : Scene) :=
  (NumberCase.number? x.count).any (eligible x)

theorem accepts_iff (x : Scene) : accepts x = true ↔ External x ∧ 0 < x.count := by
  rw [accepts,Alternating.has_number]
  simp only [← Nominal.column]
  cases NumberCase.number? x.count <;> simp [external_iff]

structure Port where
  support : Support
  act : Action
  count : Nat

def prepare (x : Scene) : List (Support × Port) :=
  ([Support.royal,.joint].filter fun u => grant x u && accepts x).map
    fun u => (u,⟨u,x.act,x.count⟩)

def Admitted (x : Scene) (u : Support) (p : Port) :=
  Reading x u ∧ External x ∧ 0 < x.count ∧ p = ⟨u,x.act,x.count⟩

def Domain (x : Scene) := (∃ u, Reading x u) ∧ External x ∧ 0 < x.count

theorem prepare_iff (x : Scene) (u : Support) (p : Port) :
    (u,p) ∈ prepare x ↔ Admitted x u p := by
  have all (v : Support) : v ∈ [Support.royal,.joint] := by cases v <;> simp
  simp only [prepare,List.mem_map,List.mem_filter,all,true_and,
    Bool.and_eq_true,grant_iff,accepts_iff,Prod.mk.injEq,Admitted]
  constructor
  · rintro ⟨_,⟨h,e,k⟩,rfl,rfl⟩
    exact ⟨h,e,k,rfl⟩
  · rintro ⟨h,e,k,rfl⟩
    exact ⟨_,⟨h,e,k⟩,rfl,rfl⟩

def first : Pass Scene Support Port where
  accepts := Domain
  allows := Admitted
  run := prepare
  checked := prepare_iff
  progress x := by
    constructor
    · rintro ⟨⟨u,h⟩,e,k⟩
      exact ⟨u,_,h,e,k,rfl⟩
    · rintro ⟨u,_,h,e,k,_⟩
      exact ⟨⟨u,h⟩,e,k⟩

/-! The full right member is obtained by processing the taught kvanip in
PastAgents. Split off *only* an. The v of the suffix is still available
to the cluster test, and the left member stays in the ṇatva window. -/

def front : Support → List Char
  | .royal => "rAja".toList
  | .joint => "saha".toList

def raw (p : Port) := front p.support ++ p.act.member
def beforeAn (p : Port) := (raw p).dropLast.dropLast

def base (u : Support) (v : Action) : String :=
  (match u with | .royal => "rāja" | .joint => "saha") ++
  (match v with | .make => "kṛtv" | .fight => "yudhv")

def expected (u : Support) (v : Action) (n : Count) : String :=
  base u v ++ match n with
    | .sg => "anā" | .du => "abhyām" | .pl => "abhiḥ"

theorem right (v : Action) :
    v.member = match v with
      | .make => "kftvan".toList
      | .fight => "yuDvan".toList := by
  cases v
  · exact PastAgents.two_tuk.2.1
  · exact PastAgents.two_tuk.2.2.1

theorem split (p : Port) :
    raw p = beforeAn p ++ ['a','n'] ∧
    PastAgents.spell (beforeAn p) = base p.support p.act ∧
    PastAgents.spell (raw p) = base p.support p.act ++ "an" := by
  simp only [beforeAn,raw,right]
  rcases p with ⟨u,v,k⟩
  cases u <;> cases v <;> exact ⟨rfl,rfl,rfl⟩

-- connects: Panini.Derivation.PastAgents | Panini.Whole.WeakStem | shield | The t of kṛt and the dh of yudh both make the v before an the last consonant of a cluster.
theorem shield (p : Port) : WeakStem.Shield (beforeAn p) := by
  have site : ∃ z c, beforeAn p = z ++ [c,'v'] ∧ StemElisions.Hal c := by
    simp only [beforeAn,raw,right]
    cases h : p.act with
    | make =>
      refine ⟨front p.support ++ "kf".toList,'t',?_,?_⟩
      · cases p.support <;> rfl
      · unfold StemElisions.Hal StemElisions.Jhal
        decide
    | fight =>
      refine ⟨front p.support ++ "yu".toList,'D',?_,?_⟩
      · cases p.support <;> rfl
      · unfold StemElisions.Hal StemElisions.Jhal
        decide
  obtain ⟨z,c,h,hc⟩ := site
  exact ⟨⟨z,c,'v',h,hc,.inr (.inr (by decide))⟩,
    z ++ [c],'v',by simp [h],.inl rfl⟩

def weakRequest (p : Port) : WeakStem.Request :=
  ⟨.ordinary (beforeAn p) .masculine,.instr,.sg⟩

-- connects: Panini.Derivation.PastAgents | Panini.Whole.WeakStem | priority | The vowel loss proposal at ṭā is live but blocked by the actual output of the kvanip attachment.
theorem priority (p : Port) :
    WeakStem.loss (beforeAn p) .inst = true ∧
    WeakStem.protectedAn (beforeAn p) .inst = true ∧
    WeakStem.grammar.outputs (weakRequest p) = [raw p ++ ['A']] := by
  have h := (WeakStem.protected_iff _ .inst).mpr (shield p)
  have i : WeakStem.weak (weakRequest p) = some .inst :=
    (WeakStem.weak_iff ..).mpr ⟨⟨rfl,rfl⟩,by decide⟩
  refine ⟨WeakStem.loss_ok ..,h,?_⟩
  change (WeakStem.derive (weakRequest p)).map Prod.snd = _
  rw [WeakStem.derive,i,(split p).1]
  have one : WeakStem.issue (weakRequest p).base =
      [WeakStem.original (weakRequest p).base] := rfl
  simp only [WeakStem.paths,one,Option.toList_some,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.map_singleton,WeakStem.finish,weakRequest,WeakStem.ordinary,h,if_true]
  rfl

/-- Read the left context of the surviving n after the weak-stem pass. -/
def pronounce (w : List Char) : String :=
  match w.reverse with
  | ending :: 'n' :: rest =>
    let pre := PastAgents.spell rest.reverse
    pre ++ (if Retroflex.nasalAfter pre == 'R' then "ṇ" else "n") ++
      PastAgents.spell [ending]
  | _ => PastAgents.spell w

theorem dental (p : Port) :
    ¬ Retroflex.Live (base p.support p.act ++ "a") ∧
    pronounce (raw p ++ ['A']) = expected p.support p.act .sg := by
  rw [← Retroflex.live_iff]
  simp only [raw,right]
  rcases p with ⟨u,v,k⟩
  cases u <;> cases v <;> exact ⟨by dsimp only; decide,rfl⟩

/-- A controlled deletion of the augment would change two decisions.
The test omits only t and follows this unlicensed history through the
ordinary weak operation, then inspects the actual pre-n context. -/
def unaugmented (u : Support) := front u ++ "kfv".toList

-- connects: Panini.Whole.WeakStem | Panini.Integration.Retroflex | tuk_effect | Without tuk the weak singular would both lose a and expose the dental n to ṛ across v.
theorem tuk_effect (u : Support) (k : Nat) :
    WeakStem.protectedAn (beforeAn ⟨u,.make,k⟩) .inst = true ∧
    ¬ Retroflex.Live (base u .make ++ "a") ∧
    WeakStem.ordinary (unaugmented u) .inst = [unaugmented u ++ ['n']] ∧
    Retroflex.Live (PastAgents.spell (unaugmented u)) := by
  refine ⟨(priority ⟨u,.make,k⟩).2.1,(dental ⟨u,.make,k⟩).1,?_⟩
  rw [← Retroflex.live_iff]
  cases u <;> decide

def padaRequest (p : Port) : An.Request :=
  ⟨PastAgents.spell (raw p),.instr,p.count,false⟩

def consonantal (p : Port) :=
  ((An.grammar true).run (padaRequest p)).map fun z => (z.1.2.1,z.2)

-- connects: Panini.Derivation.PastAgents | Panini.Whole.An | oblique | The same intact an stem goes into the pada path before bhyām and bhis, preserving the pre-loss view of final n.
theorem oblique (p : Port) (n : Count) (s : Boundary.Slot)
    (hc : Nominal.Numbered p.count n) (hs : Nominal.site .instr n = some s) :
    consonantal p = [(n,base p.support p.act ++ An.sound s)] := by
  have parse : An.Base (PastAgents.spell (raw p)) (base p.support p.act) := by
    rw [(split p).2.2,← An.parser]
    cases p.support <;> cases p.act <;> rfl
  have choose : An.choose (padaRequest p) = some (base p.support p.act,n,s) :=
    (An.choose_iff ..).mpr ⟨rfl,parse,hc,hs⟩
  simp [consonantal,An.grammar,An.derive,choose,(An.paused true s).1]

def inflect (p : Port) : List (Count × String) :=
  if p.count = 1 then (WeakStem.grammar.outputs (weakRequest p)).map
    fun w => (.sg,pronounce w)
  else consonantal p

-- connects: Panini.Whole.WeakStem | Panini.Whole.An | inflected | Number determines which boundary sees the generated van stem and which segment can be lost.
theorem inflected (p : Port) :
    inflect p = (NumberCase.number? p.count).toList.map
      (fun n => (n,expected p.support p.act n)) := by
  cases h : NumberCase.number? p.count with
  | none =>
    have zero := (NumberCase.count_iff _).1.mp h
    have empty : An.choose (padaRequest p) = none := by
      rw [An.choose_eq]
      simp [padaRequest,h]
    simp [inflect,zero,consonantal,An.grammar,An.derive,empty]
  | some n =>
    have hc := (Nominal.column _ _).mp h
    cases n with
    | sg =>
      change p.count = 1 at hc
      simp [inflect,hc,(priority p).2.2,(dental p).2]
    | du =>
      have ne : p.count ≠ 1 := by change p.count = 2 at hc; omega
      rw [inflect,if_neg ne,oblique p .du .sharedDual hc rfl]
      rfl
    | pl =>
      have ne : p.count ≠ 1 := by change 3 ≤ p.count at hc; omega
      rw [inflect,if_neg ne,oblique p .pl .instrumental hc rfl]
      rfl

def Form (p : Port) (n : Count) (w : String) :=
  Nominal.Numbered p.count n ∧ w = expected p.support p.act n

theorem inflect_iff (p : Port) (n : Count) (w : String) :
    (n,w) ∈ inflect p ↔ Form p n w := by
  rw [inflected]
  simp [Form,Option.mem_def,Nominal.column,eq_comm (a := w)]
  constructor
  · rintro ⟨_,hc,rfl,h⟩
    exact ⟨hc,h⟩
  · rintro ⟨hc,h⟩
    exact ⟨n,hc,rfl,h⟩

def second : Pass Port Count String where
  accepts p := 0 < p.count
  allows := Form
  run := inflect
  checked := inflect_iff
  progress p := by
    rw [Alternating.has_number]
    simp [Form]

theorem feeds : first.Feeds second := by
  intro x u p h
  obtain ⟨_,_,k,rfl⟩ : Admitted x u p := h
  exact k

def grammar := first.chain second feeds

def License (x : Scene) (w : String) :=
  External x ∧ ∃ u n, Reading x u ∧ Nominal.Numbered x.count n ∧ w = expected u x.act n

theorem trace_iff (x : Scene) (u : Support) (p : Port) (n : Count) (w : String) :
    ((u,p,n),w) ∈ grammar.run x ↔
      Admitted x u p ∧ Form p n w := grammar.checked ..

-- connects: Panini.Certified.Tense | Panini.Whole.WeakStem | sound_complete | The support of the past action selects the very kvanip member whose v-final cluster saves a in the singular.
-- connects: Panini.Certified.CaseAssignment | Panini.Whole.An | sound_complete | A second role occurrence and its number license the bh endings without treating the newly exposed a as an original stem ending.
theorem sound_complete (x : Scene) (w : String) :
    w ∈ grammar.outputs x ↔ License x w := by
  rw [grammar.realizes]
  change (∃ t : Support × Port × Count, Admitted x t.1 t.2.1 ∧ Form t.2.1 t.2.2 w) ↔ _
  constructor
  · rintro ⟨⟨u,p,n⟩,⟨r,e,_,eq⟩,g⟩
    change p = ⟨u,x.act,x.count⟩ at eq
    subst p
    exact ⟨e,u,n,r,g⟩
  · rintro ⟨e,u,n,r,k,q⟩
    exact ⟨(u,⟨u,x.act,x.count⟩,n),⟨r,e,(Alternating.has_number _).mpr ⟨n,k⟩,rfl⟩,k,q⟩

/-- In this vocabulary both first members have four IAST characters.
These probes distinguish licensed answers. They do not validate an
arbitrary spelling or recover a unique participant graph. -/
def probes (w : String) : Option (Support × Action × Count) := do
  let u ← match w.toList.head? with
    | some 'r' => some Support.royal
    | some 's' => some Support.joint
    | _ => none
  let v ← match (w.toList.drop 4).head? with
    | some 'k' => some Action.make
    | some 'y' => some Action.fight
    | _ => none
  let n ← match w.toList.getLast? with
    | some 'ā' => some Count.sg
    | some 'm' => some Count.du
    | some 'ḥ' => some Count.pl
    | _ => none
  return (u,v,n)

theorem distinguish (u : Support) (v : Action) (n : Count) :
    probes (expected u v n) = some (u,v,n) := by
  cases u <;> cases v <;> cases n <;> rfl

theorem inverse (x : Scene) (u : Support) (v : Action) (n : Count) :
    expected u v n ∈ grammar.outputs x ↔
      External x ∧ Reading x u ∧ x.act = v ∧ Nominal.Numbered x.count n := by
  rw [sound_complete]
  constructor
  · rintro ⟨e,b,m,h,hc,q⟩
    have d := congrArg probes q
    rw [distinguish,distinguish,Option.some.injEq,Prod.mk.injEq,Prod.mk.injEq] at d
    obtain ⟨rfl,hv,rfl⟩ := d
    exact ⟨e,h,hv.symm,hc⟩
  · rintro ⟨e,h,rfl,hc⟩
    exact ⟨e,u,n,h,hc,rfl⟩

theorem progress (x : Scene) : Domain x ↔ ∃ w, w ∈ grammar.outputs x := by
  simp only [grammar.realizes]
  exact (grammar.progress x).trans exists_comm

theorem continues {x : Scene} {u : Support} {p : Port} (h : (u,p) ∈ prepare x) :
    ∃ n w, ((u,p,n),w) ∈ grammar.run x := first.continues second feeds h

theorem bounded (x : Scene) : (grammar.run x).length ≤ 2 := by
  have cap : (prepare x).length ≤ 2 := by
    rw [prepare,List.length_map]
    exact List.length_filter_le ..
  change ((prepare x).flatMap _).length ≤ 2
  refine Nat.le_trans ?_ cap
  generalize prepare x = ys
  induction ys with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_cons]
    have one : (second.run y.2).length ≤ 1 := by
      change (inflect y.2).length ≤ 1
      rw [inflected,List.length_map]
      cases NumberCase.number? y.2.count <;> simp
    exact Nat.le_trans (Nat.add_le_add one ih) (by omega)

def maker : Scene :=
  { act := .make, time := ⟨8,6,5,⟨2,some 3⟩,[]⟩, event := 1, actor := 4,
    participant := 7, earlier := ⟨[4,7,9],[(4,7),(4,9)],[],[]⟩,
    ranking := fun _ i => if i = 7 then 2 else 1,
    parses := [(1,.rajan,some 7)], main := 2, later := ⟨[4],[],[],[]⟩, count := 1 }

def mover : Scene :=
  { maker with
    act := .fight, earlier := ⟨[7],[],[],[]⟩,
    links := [(4,.action 1),(7,.action 1)], incentives := [(4,7)] }

def both (x : Scene) : Scene := {x with parses := (1,.saha,none) :: x.parses}

theorem examples :
    grammar.outputs maker = ["rājakṛtvanā"] ∧
    grammar.outputs (both mover) = ["rājayudhvanā","sahayudhvanā"] ∧
    grammar.outputs {both maker with count := 2} = ["rājakṛtvabhyām","sahakṛtvabhyām"] ∧
    grammar.outputs {mover with count := 9} = ["rājayudhvabhiḥ"] := by decide

theorem controls :
    grammar.outputs {both maker with ranking := fun _ i => if i = 9 then 3 else 1} =
      ["sahakṛtvanā"] ∧
    grammar.outputs {mover with incentives := [(7,4)]} = [] ∧
    grammar.outputs {mover with parses := [(1,.rajan,some 9)]} = [] ∧
    grammar.outputs {maker with time := {maker.time with more := [⟨6,some 2⟩]}} = [] ∧
    grammar.outputs {maker with main := 1} = [] ∧
    grammar.outputs {maker with marks := [⟨⟨2,4,.agent⟩,some .ting⟩]} = [] ∧
    grammar.outputs {maker with denotes := .object} = [] ∧
    grammar.outputs {maker with count := 0} = [] ∧
    "rājakṛtvnā" ∉ grammar.outputs maker ∧
    "rājakṛtvaṇā" ∉ grammar.outputs maker ∧
    "rājakṛtvaiḥ" ∉ grammar.outputs {maker with count := 3} := by decide

end Panini.Whole.RoyalPast
