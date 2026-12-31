import Panini.Whole.Source
import Panini.Whole.ExtentScan
import Panini.Whole.EchoPair
import Panini.Whole.BhujSuffix
import Panini.Certified.Coordination

/-!
# From the companion's evidence to a ṇamul construction, 3.4.52–58

The input represents one proposed dependency, with occurrences indexed
consistently across event evidence, prior expression and word dependencies.
The actor is the mover for separation. The object reading here uses 1.4.49
and ordinary 2.3.2. A time complement here measures the whole intervening
act in discrete units [start, next), under the 2.3.5–6 extent analysis.
These are three restricted analyses of the uncompounded companion. Other
case sources and competing kāraka designations are outside the fragment.

The grammatical number, lexical analysis, meaning of haste, technical
svāṅga and injury data, habitual construal and adjacent principal
activities are supplied. The two 3.4.56 readings are kept distinct even
if both qualify. For distribution we use a singular designation with at
least two different referents covered by the very same predication.
Only doubling due to 3.4.56 is tracked here. Other rules may independently
apply. The output preserves the underlying suP citation and the marked
verbal string in both constructions. Echoes copy whole grammatical forms
identified by token, before spelling. No phonology or pitch inference,
independent ktvā route, or actual compound ending deletion is asserted.

Kāśikā 3.4.52–58, particularly the separate and joined alternatives
and the two possible doubling sites at 56, and 2.2.19–21 on priority:
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
See also the scoped readings in Certified.Absolutives, Whole.Source,
Whole.ExtentScan, Certified.Relations and Certified.Repetition.
-/

namespace Panini.Whole.RushKrt

open Batch Certified
open Batch.B063 (Case Count)
open Certified.Absolutives

/-- These are facts about the proposed companion's relation to the
earlier predicate. No grammatical case or suffix is an input. -/
inductive Basis where
  | motion (before after refBefore refAfter : Nat)
  | goal (scene : B015.Scene) (priority : Nat → Relations.Scale)
  | interval (pieces : List (CaseAssignment.Subject × Measure.Segment))
      (ended achieved : List Nat)

structure Request where
  nominal : Nat
  event : Nat
  edges : List (Nat × Nat)
  lemma : String
  verb : Verb
  basis : Basis
  actor : Nat
  laterActor : Nat
  start : Nat
  next : Nat
  number : Count := .sg
  marks : List CaseAssignment.Expression := []
  reading : Construal := .ordinary
  limb : Option Loss := none
  pain : Intensity := .none
  referents : List Nat := []
  covered : List (Nat × Nat) := []
  recurrent : Bool := false
  principal : Nat := 0
  previous : Option (Nat × Nat) := none

def slot (x : Request) (r : CaseAssignment.Role) : CaseAssignment.Argument :=
  ⟨⟨x.event,x.nominal,r⟩,x.marks⟩

def departure (x : Request) (a b c d : Nat) : Whole.Source.Data :=
  let before := if a = c then [x.nominal] else []
  let after := if b = d then [x.nominal] else []
  let links := x.edges.map fun p => (p.1,Designations.Head.action p.2)
  ⟨⟨x.event,links,x.nominal⟩,.breakContact [⟨x.event,x.actor,before,after⟩]⟩

theorem departure_iff (x : Request) (a b c d : Nat) :
    Whole.Source.test (departure x a b c d) = true ↔
      (x.nominal,x.event) ∈ x.edges ∧ x.nominal ≠ x.actor ∧ a = c ∧ b ≠ d := by
  rw [Whole.Source.supports]
  by_cases h : a = c <;> by_cases k : b = d <;>
    simp [Whole.Source.Supports,Whole.Source.InScope,departure,h,k,List.mem_map,Prod.exists]

def segment (x : Request) (pieces : List (CaseAssignment.Subject × Measure.Segment))
    (ended achieved : List Nat) : Measure.Record :=
  ⟨.time,⟨x.start,x.next⟩,.action x.event,pieces,ended,achieved⟩

def row (x : Request) : Case :=
  match x.basis with
  | .motion .. => .abl
  | _ => .acc

def checkCase (x : Request) :=
  match x.basis with
  | .motion a b c d =>
    Whole.Source.test (departure x a b c d) &&
      Arguments.ordinary (Cases.canonical (slot x .source) x.number .abl)
  | .goal s f =>
    Relations.wanted ⟨⟨s,x.nominal,[.karman]⟩,x.actor,f⟩ &&
      Arguments.ordinary (Cases.canonical (slot x .object) x.number .acc)
  | .interval pieces ended achieved =>
    Measure.fast.accept (Cases.canonical (segment x pieces ended achieved) x.number .acc)

/-- A pointwise description of coverage. Even overlapping pieces must
leave no hole and be attributed to this particular intervening event. -/
def CaseLaw (x : Request) : Prop :=
  match x.basis with
  | .motion a b c d =>
    ((x.nominal,x.event) ∈ x.edges ∧ x.nominal ≠ x.actor ∧ a = c ∧ b ≠ d) ∧
      CaseAssignment.Unexpressed (slot x .source)
  | .goal s f =>
    (Relations.Principal s x.actor ∧ x.nominal ∈ s.participants ∧
      f x.actor x.nominal ≠ 0 ∧ ∀ p ∈ s.participants, f x.actor p ≤ f x.actor x.nominal) ∧
      CaseAssignment.Unexpressed (slot x .object)
  | .interval pieces ended achieved =>
    (x.start < x.next ∧ ∀ i, x.start ≤ i → i < x.next →
      ∃ u, (.action x.event,u) ∈ pieces ∧ u.start ≤ i ∧ i < u.stop) ∧
      ¬(x.event ∈ ended ∧ x.event ∈ achieved)

theorem case_iff (x : Request) : checkCase x = true ↔ CaseLaw x := by
  unfold checkCase CaseLaw
  cases x.basis with
  | motion =>
    simp only [Bool.and_eq_true,departure_iff,Arguments.ordinary_exact,
      Arguments.Prescribed,Cases.reads_iff]
    simp [Cases.canonical,slot,Arguments.row]
  | goal =>
    simp only [Bool.and_eq_true,Relations.exactGoal.iff_spec,Arguments.ordinary_exact,
      Arguments.Prescribed,Cases.reads_iff]
    simp [Relations.wantedSpec,Relations.Maximal,Cases.canonical,slot,Arguments.row]
  | interval =>
    simp only [Measure.fast_iff,Measure.Licenses,Cases.reads_iff]
    simp [Cases.canonical,Measure.Full,Measure.Met,Measure.Witness,
      Measure.Inside,segment,and_imp]

/-! A single proposed dependency is used as the upapada edge if it
licenses the marked formation. The two members at this stage are
nonfinite. The second key indexes the exact verbal occurrence. -/

inductive Branch where
  | leave | hurry | limb | suffering | each | often | pause | name
  deriving DecidableEq

def Branch.number : Branch → Nat
  | .leave => 52
  | .hurry => 53
  | .limb => 54
  | .suffering => 55
  | .each | .often => 56
  | .pause => 57
  | .name => 58

def inventory : List Branch :=
  [.leave,.hurry,.limb,.suffering,.each,.often,.pause,.name]

theorem all (b : Branch) : b ∈ inventory := by cases b <;> decide

def noun (x : Request) : Certified.Repetition.Form :=
  {key := x.lemma, ending := [B063.sup (row x) x.number]}

def verbal (x : Request) : Certified.Repetition.Form :=
  {key := toString x.event, front := x.verb.pre, ending := [Bhuj.suffixText .namul]}

def targets (x : Request) :=
  (x.covered.filter (fun p => p.1 == x.event)).map Prod.snd

theorem targets_iff (x : Request) (j : Nat) :
    j ∈ targets x ↔ (x.event,j) ∈ x.covered := by
  simp [targets,List.mem_map]

def across (x : Request) : Certified.Repetition.Context :=
  {form := noun x, category := .sup, relation := .action,
   extension := x.referents, covered := targets x}

def habitual (x : Request) : Certified.Repetition.Context :=
  {form := verbal x, category := .indeclinableKrt, primary := true, continuous := x.recurrent}

def echoTest (s : Certified.Repetition.Context) :=
  Certified.Repetition.repeatedActs (Certified.Repetition.doubleAt s)

def Spread (x : Request) :=
  (∃ i ∈ x.referents, ∃ j ∈ x.referents, j ≠ i) ∧
    ∀ j ∈ x.referents, (x.event,j) ∈ x.covered

theorem across_iff (x : Request) : echoTest (across x) = true ↔ Spread x := by
  simp [echoTest,Certified.Repetition.doubleAt,Certified.Repetition.exactRepeatedActs.iff_spec,
    Certified.Repetition.RepeatedActsSpec,Certified.Repetition.Nitya,
    Certified.Repetition.Distribution,across,targets_iff,Spread,← Certified.Repetition.repeat_iff]

theorem habitual_iff (x : Request) : echoTest (habitual x) = true ↔ x.recurrent = true := by
  simp [echoTest,Certified.Repetition.doubleAt,Certified.Repetition.exactRepeatedActs.iff_spec,
    Certified.Repetition.RepeatedActsSpec,Certified.Repetition.Nitya,
    Certified.Repetition.Distribution,habitual,← Certified.Repetition.repeat_iff]

def sourceRole (x : Request) : Role :=
  match x.basis with
  | .motion .. => .source
  | .goal .. => .object
  | .interval .. => .other

def timeWord (x : Request) : Option Dimension :=
  match x.basis with
  | .interval .. => some .time
  | _ => none

def earlier (x : Request) : Earlier :=
  {c := {verb := x.verb, word := attach x.verb .namul},
   agent := x.actor, mainAgent := x.laterActor, time := x.start, mainTime := x.next,
   gramCase := some (row x), lemma := x.lemma, role := sourceRole x,
   construal := x.reading, limb := x.limb, suffering := x.pain, measured := timeWord x}

def test (x : Request) : Branch → Bool
  | .leave => rushFrom (earlier x)
  | .hurry => rushAcc (earlier x)
  | .limb => nonvital (earlier x)
  | .suffering => distress (earlier x)
  | .each => entry ⟨earlier x,
      if x.number == .sg && echoTest (across x) then .everyItem else .restricted,.single⟩
  | .often => entry ⟨earlier x,.restricted,
      if echoTest (habitual x) then .repeated else .single⟩
  | .pause => interrupt ⟨earlier x,x.principal,x.previous⟩
  | .name => byName (earlier x)

def Entrance (r : Root) := r = .vish ∨ r = .pat ∨ r = .pad ∨ r = .skand

def Condition (x : Request) : Branch → Prop
  | .leave => x.reading = .haste ∧ row x = .abl
  | .hurry => x.reading = .haste ∧ row x = .acc
  | .limb => x.limb = some .survives ∧ row x = .acc
  | .suffering => (∃ loss, x.limb = some loss) ∧ x.pain = .whole ∧ row x = .acc
  | .each => Entrance x.verb.key ∧ (x.number = .sg ∧ Spread x) ∧ row x = .acc
  | .often => Entrance x.verb.key ∧ x.recurrent = true ∧ row x = .acc
  | .pause => (x.verb.key = .asThrow ∨ x.verb.key = .trsh) ∧
      (∃ ps e a, x.basis = .interval ps e a) ∧
      (∃ t, x.previous = some (x.principal,t) ∧ t < x.start) ∧ row x = .acc
  | .name => x.lemma = "nāman" ∧ ((x.verb.key = .dish ∧
      ∃ front, x.verb.pre = front ++ ["ā"]) ∨ x.verb.key = .grah) ∧ row x = .acc

def Prior (x : Request) := x.actor = x.laterActor ∧ x.start < x.next

theorem from_iff (x : Request) : sourceRole x = .source ↔ row x = .abl := by
  unfold sourceRole row
  cases x.basis <;> simp

theorem time_iff (x : Request) :
    timeWord x = some .time ↔ ∃ ps e a, x.basis = .interval ps e a := by
  unfold timeWord
  cases x.basis <;> simp

theorem test_iff (x : Request) (b : Branch) :
    test x b = true ↔ Condition x b ∧ Prior x := by
  cases b <;>
    simp [test,exactRushFrom.iff_spec,exactRushAcc.iff_spec,exactNonvital.iff_spec,
      exactDistress.iff_spec,exactEntry.iff_spec,exactInterrupt.iff_spec,exactByName.iff_spec,
      RushFromSpec,RushAccSpec,NonvitalSpec,DistressSpec,EntrySpec,InterruptSpec,ByNameSpec,
      SecondCase,Gerund,Anterior,Takes,earlier,attach,Governed,Condition,Prior,Entrance,
      from_iff,time_iff,across_iff,habitual_iff,List.append_assoc,and_assoc]

/-- Only the selected prescription contributes to the jointly available
suffixes. At 52–58 each such list has one element. -/
def affix : Coordination.Suffix := ⟨"ṇamul",(Bhuj.suffixText .namul).toList⟩

theorem am : affix.audible = ['a','m'] ∧ Bhuj.avyaya .namul = true ∧
    Bhuj.Affix .namul :=
  ⟨rfl,(Bhuj.stable .namul).2.2.1,Bhuj.affix .namul⟩

def frame (x : Request) (b : Branch) : Coordination.Gerund :=
  let pair : Coordination.Pair :=
    ⟨⟨x.nominal,x.lemma,none⟩,⟨x.event,(verbal x).key,none⟩,x.edges⟩
  ⟨⟨⟨pair,[]⟩,x.edges⟩,if Bhuj.avyaya .namul then [x.event] else [],
    .thirdFourth b.number,[affix],affix⟩

def Linked (x : Request) := x.nominal ≠ x.event ∧ (x.nominal,x.event) ∈ x.edges

def Forms (x : Request) (p : Coordination.Plan) :=
  p = .separate [x.nominal,x.event] ∨ p = .join .tatpurusa [x.nominal,x.event]

theorem decidePlan (x : Request) (b : Branch) (p : Coordination.Plan) :
    Coordination.upapadaDecision ⟨frame x b,p⟩ = true ↔ Linked x ∧ Forms x p := by
  have h : (frame x b).frame.context.words.y.id ∈ (frame x b).indeclinables := by
    simp [frame,am.2.1]
  have s : Coordination.Series (frame x b).source := by
    refine ⟨b.number,rfl,?_,?_⟩ <;> cases b <;> decide
  rw [Coordination.both_in_series _ h s (.inl am.1)]
  simp [Coordination.Bound,Coordination.Upapada,Coordination.Compatible,
    Coordination.Choice,Coordination.Pair.ids,frame,am.2.1,Linked,Forms,and_assoc]
  exact fun _ e _ => Or.inl e

def plans (x : Request) (b : Branch) :=
  (Coordination.offers .tatpurusa [x.nominal,x.event] .optional).filter
    fun p => Coordination.upapadaDecision ⟨frame x b,p⟩

theorem plans_iff (x : Request) (b : Branch) (p : Coordination.Plan) :
    p ∈ plans x b ↔ Linked x ∧ Forms x p := by
  rw [plans,List.mem_filter,decidePlan]
  exact and_iff_right_of_imp fun h => by
    rcases h.2 with rfl|rfl <;> simp [Coordination.offers]

/-- The echo holds the repeated unit, both occurrence labels and the
track of the second occurrence. Its token address identifies the site. -/
abbrev Echoes := Option (Nat × Echo.Pair)

def copies (x : Request) : Branch → Coordination.Plan → Echoes
  | .each,.separate _ => some (x.nominal,Echo.pair (noun x))
  | .often,.separate _ => some (x.event,Echo.pair (verbal x))
  | _,_ => none

def Doubling (x : Request) (b : Branch) (p : Coordination.Plan) (out : Echoes) : Prop :=
  match b,p with
  | .each,.separate _ =>
    ∃ q, out = some (x.nominal,q) ∧ Echo.Copies ⟨4,noun x,[]⟩ (noun x) q
  | .often,.separate _ =>
    ∃ q, out = some (x.event,q) ∧ Echo.Copies ⟨4,verbal x,[]⟩ (verbal x) q
  | _,_ => out = none

theorem copies_iff (x : Request) (b : Branch) (p : Coordination.Plan) (out : Echoes) :
    Doubling x b p out ↔ out = copies x b p := by
  cases b <;> cases p <;> simp [Doubling,copies,Echo.presentation,Echo.scope]

structure Result where
  branch : Branch
  plan : Coordination.Plan
  lemma : String
  cas : Case
  citation : String
  marked : List Piece
  echo : Echoes
  deriving DecidableEq

def build (x : Request) (b : Branch) (p : Coordination.Plan) : Result :=
  ⟨b,p,x.lemma,row x,B063.sup (row x) x.number,(earlier x).c.word,copies x b p⟩

def emit (x : Request) (b : Branch) := (plans x b).map (build x b)

def run (x : Request) :=
  if checkCase x then (inventory.filter (test x)).flatMap (emit x) else []

def Licensed (x : Request) (b : Branch) :=
  CaseLaw x ∧ Linked x ∧ Prior x ∧ Condition x b

/-- The specification states semantic and temporal conditions and
recovers the uncompounded label from the citation by the inverse suP
paradigm. The complete root address and preverbs survive. -/
def Evidence (x : Request) (y : Result) :=
  Licensed x y.branch ∧ Forms x y.plan ∧ y.lemma = x.lemma ∧ y.cas = row x ∧
    (y.cas,x.number) ∈ B063.readSup y.citation ∧
    y.marked = (x.verb.pre.map Piece.pre ++ [.dhatu x.verb.key x.verb.index]) ++ [.krt .namul] ∧
    Doubling x y.branch y.plan y.echo

theorem shape (x : Request) (y : Result) :
    Evidence x y ↔ Licensed x y.branch ∧ Forms x y.plan ∧ y = build x y.branch y.plan := by
  rcases y with ⟨b,p,l,c,a,w,d⟩
  simp [Evidence,build,B063.readSupIff,copies_iff,earlier,attach,List.append_assoc,and_assoc]
  rintro _ _ _ rfl _ _
  exact eq_comm

-- connects: Panini.Whole.Source | Panini.Whole.ExtentScan | complete | Source, object or time evidence determines the case entering 3.4.52–58, then the actual optional construction and whole-form repetition.
theorem complete (x : Request) (y : Result) :
    y ∈ run x ↔ Evidence x y := by
  rw [shape,run]
  split
  · rename_i h
    have c := (case_iff x).mp h
    simp only [List.mem_flatMap,List.mem_filter,all,true_and,test_iff,emit,List.mem_map,plans_iff]
    constructor
    · rintro ⟨b,⟨a,t⟩,p,⟨k,f⟩,rfl⟩
      exact ⟨⟨c,k,t,a⟩,f,rfl⟩
    · rintro ⟨⟨_,k,t,a⟩,f,e⟩
      exact ⟨_,⟨a,t⟩,_,⟨k,f⟩,e.symm⟩
  · rename_i h
    simp [Licensed,mt (case_iff x).mpr h]

/-- Neither an unavailable branch nor a mismatch blocks another
independent grant. Every granted branch extends in both ways. -/
theorem both (x : Request) (b : Branch) :
    (build x b (.join .tatpurusa [x.nominal,x.event]) ∈ run x ∧
      build x b (.separate [x.nominal,x.event]) ∈ run x) ↔ Licensed x b := by
  rw [complete,complete,shape,shape]
  simp [build,Forms]

theorem productive (x : Request) : run x ≠ [] ↔ ∃ b, Licensed x b := by
  constructor
  · intro h
    obtain ⟨y,m⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨_,((complete x y).mp m).1⟩
  · rintro ⟨b,h⟩
    exact List.ne_nil_of_mem (((both x b).mpr h).1)

/-- All scans use finite lists or the terminating interval merge of
Whole.Measure. Each reading produces at most two histories. -/
theorem bound (x : Request) : (run x).length ≤ 16 := by
  have per (b : Branch) : (emit x b).length ≤ 2 := by
    rw [emit,List.length_map,plans]
    exact List.length_filter_le _ _
  have many (bs : List Branch) : (bs.flatMap (emit x)).length ≤ 2 * bs.length := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      have := per b
      omega
  rw [run]
  split
  · exact Nat.le_trans (many _) (Nat.mul_le_mul_left 2 (List.length_filter_le _ inventory))
  · decide

/-- Within these case families only the separation reading can be
recovered from an ablative. The lexical meanings alone cannot determine
which of the other six prescriptions contributed an accusative. -/
theorem ablative (x : Request) (y : Result) (h : y ∈ run x) :
    y.branch = .leave ↔ y.cas = .abl := by
  obtain ⟨⟨_,_,_,law⟩,_,_,c,_⟩ := (complete x y).mp h
  rw [c]
  generalize y.branch = b at law ⊢
  clear h
  cases b <;> simp [Condition] at law ⊢ <;> simp_all

/-- The copied expression itself satisfies 8.1.4 with the evidence
of the very branch that licensed ṇamul. No such echo occurs inside
the tatpuruṣa. -/
theorem echo_source (x : Request) (y : Result) (i : Nat) (q : Echo.Pair)
    (h : y ∈ run x) (k : y.echo = some (i,q)) :
    y.plan = .separate [x.nominal,x.event] ∧
    ((y.branch = .each ∧ i = x.nominal ∧
      Certified.Repetition.RepeatedActsSpec ⟨across x,q.copies⟩) ∨
     (y.branch = .often ∧ i = x.event ∧
      Certified.Repetition.RepeatedActsSpec ⟨habitual x,q.copies⟩)) := by
  obtain ⟨⟨_,_,_,a⟩,f,e⟩ := (shape x y).mp ((complete x y).mp h)
  rw [e] at k
  change copies x y.branch y.plan = some (i,q) at k
  rcases f with f | f
  · refine ⟨f,?_⟩
    rw [f] at k
    generalize y.branch = b at a k ⊢
    cases b <;> simp [copies] at k
    · obtain ⟨rfl,rfl⟩ := k
      exact .inl ⟨rfl,rfl,(Certified.Repetition.exactRepeatedActs.iff_spec
        (Certified.Repetition.doubleAt (across x))).mp ((across_iff x).mpr a.2.1.2)⟩
    · obtain ⟨rfl,rfl⟩ := k
      exact .inr ⟨rfl,rfl,(Certified.Repetition.exactRepeatedActs.iff_spec
        (Certified.Repetition.doubleAt (habitual x))).mp ((habitual_iff x).mpr a.2.1)⟩
  · rw [f] at k
    generalize y.branch = b at k
    cases b <;> simp [copies] at k

/-! Worked readings adapted from the Kāśikā, with numerical models of
the earlier action. The event is token 8, its companion token 2 and
the common actor 1. Changes to one piece of evidence are controls. -/

def bed : Request :=
  {nominal := 2, event := 8, edges := [(2,8)],
   lemma := "śayyā", verb := {key := .stha, pre := ["ud"]},
   basis := .motion 5 7 5 8, actor := 1, laterActor := 1, start := 1, next := 3,
   reading := .haste}

def stick : Request :=
  {bed with
   lemma := "yaṣṭi", verb := {key := .grah},
   basis := .goal ⟨[1,2,3],[(1,2),(1,3)],[],[]⟩ (fun _ y => if y = 2 then 2 else 1)}

def branches (x : Request) := (run x).map Result.branch

theorem haste_examples :
    (run bed).map (fun y => (y.branch,y.cas,y.citation,y.plan,y.marked)) =
      [(.leave,.abl,"ṅasi",.join .tatpurusa [2,8],[.pre "ud",.dhatu .stha 0,.krt .namul]),
       (.leave,.abl,"ṅasi",.separate [2,8],[.pre "ud",.dhatu .stha 0,.krt .namul])] ∧
    (run stick).map (fun y => (y.branch,y.cas,y.citation)) =
      [(.hurry,.acc,"am"),(.hurry,.acc,"am")] ∧
    run {bed with basis := .motion 5 7 5 7} = [] ∧
    run {bed with reading := .ordinary} = [] ∧
    run {stick with marks := [⟨⟨8,2,.object⟩,some .krt⟩]} = [] ∧
    run {stick with edges := [(8,2)]} = [] ∧
    run {stick with laterActor := 3} = [] ∧ run {stick with next := 1} = [] := by
  decide +kernel

def brow : Request :=
  {stick with
   lemma := "bhrū", verb := {key := .other, pre := ["vi"]},
   reading := .ordinary, limb := some .survives}

def chest : Request :=
  {brow with
   lemma := "uras", verb := {key := .other, index := 1, pre := ["prati"]},
   limb := some .fatal, pain := .whole}

theorem body_examples :
    branches brow = [.limb,.limb] ∧ branches chest = [.suffering,.suffering] ∧
    run {chest with pain := .partialArea} = [] ∧ run {chest with limb := none} = [] ∧
    branches {brow with pain := .whole} = [.limb,.limb,.suffering,.suffering] := by
  decide +kernel

def house : Request :=
  {stick with
   lemma := "geha", verb := {key := .vish, pre := ["anu","pra"]},
   reading := .ordinary, referents := [10,11], covered := [(8,10),(8,11)]}

def sites (x : Request) :=
  (run x).map fun y => (y.branch,y.echo.map Prod.fst)

theorem entry_examples :
    sites house = [(.each,none),(.each,some 2)] ∧
    sites {house with recurrent := true, covered := []} =
      [(.often,none),(.often,some 8)] ∧
    run {house with covered := [(8,10),(9,11)]} = [] ∧
    run {house with referents := [10,10]} = [] ∧
    run {house with verb := {key := .grah}} = [] := by
  decide +kernel

def water : Request :=
  {bed with
   lemma := "dvyaha", verb := {key := .asThrow, pre := ["ati"]},
   reading := .ordinary, principal := 20, previous := some (20,0),
   basis := .interval [(.action 8,⟨2,3⟩),(.action 8,⟨1,2⟩)] [] []}

def mention : Request :=
  {stick with lemma := "nāman", verb := {key := .dish, pre := ["ā"]}, reading := .ordinary}

theorem interval_and_name :
    branches water = [.pause,.pause] ∧ run {water with previous := some (21,0)} = [] ∧
    run {water with basis := .interval [(.action 8,⟨1,2⟩),(.action 9,⟨2,3⟩)] [] []} = [] ∧
    run {water with basis := .interval [(.action 8,⟨1,3⟩)] [8] [8]} = [] ∧
    branches mention = [.name,.name] ∧
    branches {mention with verb := {key := .grah}} = [.name,.name] ∧
    run {mention with verb := {key := .dish, pre := ["ā","pra"]}} = [] ∧
    run {mention with lemma := "yaṣṭi"} = [] := by
  -- Evaluate the small intervals by the proven equivalent expansion.
  simp only [branches,run,checkCase,water,Measure.equivalent]
  decide +kernel

end Panini.Whole.RushKrt
