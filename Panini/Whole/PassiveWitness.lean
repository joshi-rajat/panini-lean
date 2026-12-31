import Panini.Derivation.PassiveStems
import Panini.Whole.Arguments
import Panini.Whole.FriendStem
import Panini.Certified.Absolutives

/-!
# One cow, two agents of obstruction

Kāśikāvṛtti on 3.1.64, both examples just before the Nyāsa
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.64.htm
gives *anvavāruddha gauḥ svayam eva* and *anvavārodhi gauḥ gopālakena*.
The Nyāsa explains why the inherited ciṇ is blocked in the first.
The two luṅ forms agree with PassiveStems.acting_words and passive_words
on this reading. Here the same finite role that selects the verb discharges
one nominal relation. In particular, ciṇ removing ta does not undo the
object's expression. Compare the Kāśikā's mention of agent and object at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.69.htm
and the restrictions on transfer at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.87.htm

Case assignment follows the ordinary single-relation analysis in Arguments
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.1.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.18.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.46.htm
The new go cell is outside FriendStem.Live. Its unguarded issue and grade
tests apply, with final s retained before pause as in the first example of
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.90.htm

Scope is analysed anu + ava + rudh in obstruction, one overt cow as
third-singular controller, no additional object in self-action, one overt
masculine gopālaka group if different. No omitted external agent, reflexive
object, other expression channel, other voice, address, accent or connected
sandhi. The adjunct svayam eva is evidence for the reading and is not
generated. The dual and plural dependents are predictions. Changing only the
prior patient to a tool is a negative control on transfer.
-/

namespace Panini.Whole.PassiveWitness

open Batch Grammar Derivation Certified
open Certified.CaseAssignment
open B063 (Case Count)
open Paradigm (Cell)
open Integration.NumberCase (number? count_iff)

/-- The group identifier and its cardinality are separate. The current
event identifies the cow. The earlier event is comparison evidence only.
B036 has no obstruction constructor, so its effect tags are opaque
comparison labels here. The lexical sense is fixed independently. -/
structure Input where
  study : B036.Comparison
  actor : Nat
  count : Nat

def cow (x : Input) := x.study.now.participant

def Transfer (x : Input) :=
  x.actor = cow x ∧ x.count = 1 ∧ x.study.priorRole = .patient ∧
    x.study.prior.participant = cow x ∧ x.study.prior.effect = x.study.now.effect

def Domain (x : Input) := Transfer x ∨ x.actor ≠ cow x ∧ 0 < x.count

/-- The target is always the cow. Try the agent and the object as
possible readings of this luṅ. An action denotation has no nominal
controller here. In self-action the current use is intransitive. -/
def site (x : Input) (r : Role) : Slot :=
  ⟨0, if r = .agent then x.actor else cow x, r⟩

def assignment (x : Input) (r : Role) : Absolutives.Assignment :=
  { affix := .lakara .lung
    result := if r = .agent then .agent else .object
    valency := if x.actor = cow x then .intransitive else .objectIntended }

def candidates (x : Input) :=
  [Role.agent,.object].filter fun r =>
    (site x r).nominal == cow x && Absolutives.finite (assignment x r)

theorem controller (x : Input) :
    candidates x = if x.actor = cow x then [.agent] else [.object] := by
  have a (r : Role) : Absolutives.finite (assignment x r) = true ↔
      r = .agent ∨ x.actor ≠ cow x := by
    rw [Absolutives.exactFinite.iff_spec]
    by_cases h : x.actor = cow x <;> by_cases k : r = .agent <;>
      simp [Absolutives.FiniteSpec,Absolutives.Passive,assignment,h,k]
  by_cases h : x.actor = cow x <;> simp [candidates,List.filter_cons,site,a,h]

/-- Past is computed on the actual reading. Only an agent must also
match the singular controller in number. No fallback on failed transfer. -/
def verbs (x : Input) : List (Role × String) :=
  (candidates x).flatMap fun r =>
    let ws := if r = .agent then
        if x.count = 1 then PassiveStems.past .rudh (.acting x.study) else []
      else PassiveStems.past .rudh .passive
    ws.map fun v => (r,v)

private theorem same (s : B036.Comparison) :
    s.prior = s.now ↔ s.prior.participant = s.now.participant ∧
        s.prior.effect = s.now.effect := by
  rcases s with ⟨_,⟨_,_⟩,⟨_,_⟩,_⟩
  simp

-- connects: Panini.Certified.Absolutives | Panini.Derivation.PassiveStems | verbs_eq | Nominal identity and actual luṅ valency determine whether the tested transfer or the ordinary ciṇ route supplies the verb.
theorem verbs_eq (x : Input) :
    verbs x = if x.actor = cow x then
      (if x.count = 1 ∧ x.study.priorRole = .patient ∧ x.study.prior = x.study.now
       then [(.agent,"anvavāruddha")] else [])
      else [(.object,"anvavārodhi")] := by
  rw [verbs,controller]
  by_cases eq : x.actor = cow x
  · simp only [if_pos eq,List.flatMap_singleton,if_true,
      (PassiveStems.acting_words .rudh x.study).2,PassiveStems.Licit]
    by_cases n : x.count = 1 <;>
      by_cases h : x.study.priorRole = .patient ∧ x.study.prior = x.study.now <;>
        simp only [n,h,if_true,if_false,true_and,false_and,List.map_singleton,List.map_nil] <;>
          rfl
  · simp only [if_neg eq,List.flatMap_singleton,reduceCtorEq,if_false,
      (PassiveStems.passive_words .rudh).2]
    rfl

/-- This channel records semantic expression even if the ending has
disappeared. Compare the role and participant, not just the event. -/
def argument (target expressed : Slot) : Argument :=
  ⟨target,[⟨expressed,some .ting⟩]⟩

def rows (target expressed : Slot) := Arguments.simple.plan.rows (argument target expressed)

theorem rows_eq (s t : Slot) (n : B026.Count) :
    rows s t n = [if s = t then .nom else Arguments.row s.role] := by
  have no : Unexpressed (argument s t) ↔ s ≠ t := by
    simp [Unexpressed,argument,ne_comm]
  have test (c : Case) : Arguments.ordinary (Cases.canonical (argument s t) (Cases.count n) c) =
      decide (c = if s = t then .nom else Arguments.row s.role) := by
    apply Bool.eq_iff_iff.mpr
    rw [Arguments.ordinary_exact,Arguments.Prescribed,Cases.reads_iff,Cases.reads_iff]
    simp only [Cases.canonical,no]
    by_cases h : s = t <;> simp [h,argument]
  change (Cases.allCases.filter (fun c =>
    Arguments.ordinary (Cases.canonical (argument s t) (Cases.count n) c))) = _
  simp only [test]
  cases (if s = t then Case.nom else Arguments.row s.role) <;> rfl

/-- Extend the o-final grade path through the singular ending su.
FriendStem.finish only handles other cells. Here s remains present. -/
def go (c : Case) : List String :=
  match FriendStem.issue ⟨.ox,c,1,false⟩ .sg with
  | some .su =>
    let e := FriendStem.prepare ⟨.ox,false,.su⟩
    Nominal.edges (FriendStem.spell (e.front ++ [e.last,e.right]))
  | _ => []

open FriendStem in
-- connects: Panini.Whole.FriendStem | Panini.Whole.Surface | go_nom | The newly admitted o-final nominative carries the ṇit grade through the intact s to a pausal visarga.
theorem go_nom : go .nom = ["gauḥ"] := by
  have issueSu : issue ⟨.ox,.nom,1,false⟩ .sg = some .su :=
    (issue_iff ..).mpr ⟨rfl,rfl⟩
  have edge : prepare ⟨.ox,false,.su⟩ =
      ⟨[.p .g],.p .au,.p .s,false⟩ := by
    simp only [prepare,nasal_iff,address_iff,grade_iff,locative_iff]
    rfl
  simp only [go,issueSu,edge]
  rfl

def subject (x : Input) (r : Role) : List (Case × String) :=
  (rows (site x r) (site x r) .singular).flatMap fun c =>
    (go c).map fun w => (c,w)

theorem subject_eq (x : Input) (r : Role) : subject x r = [(.nom,"gauḥ")] := by
  simp only [subject,rows_eq,if_true,List.flatMap_singleton,go_nom,List.map_singleton]

def herders (x : Input) (r : Role) :=
  CaseRealization.generate (rows (site x .agent) (site x r)) "gopālaka" .masc x.count

private theorem distinct (x : Input) : site x .agent ≠ site x .object := by
  simp [site]

-- connects: Panini.Whole.Arguments | Panini.Derivation.CaseRealization | herders_iff | The passive's actual expression record filters all readings of the dependent at its own number.
theorem herders_iff (x : Input) (c : Case) (n : Count) (w : String) :
    ((c,n),w) ∈ herders x .object ↔
      Nominal.Numbered x.count n ∧ (c,n) ∈ Paradigm.analyze "gopālaka" .masc w ∧
        c = .instr := by
  rw [herders,CaseRealization.generate_iff,CaseRealization.mem_analyze,
    Nominal.column,rows_eq,if_neg (distinct x),List.mem_singleton]
  rfl

abbrev Trace := Role × Case × Option Cell
abbrev Text := String × String × Option String

def run (x : Input) : List (Trace × Text) :=
  (verbs x).flatMap fun (r,v) =>
    (subject x r).flatMap fun (c,w) =>
      if r = .agent then [((r,c,none),(v,w,none))]
      else (herders x r).map fun (cn,y) => ((r,c,some cn),(v,w,some y))

/-- Independent check against the role in the event comparison and
a full inverse paradigm. The case of a syncretic dependent is required. -/
def Reading (x : Input) (t : Trace) (o : Text) : Prop :=
  t.2.1 = .nom ∧ o.2.1 = "gauḥ" ∧
    ((Transfer x ∧ t.1 = .agent ∧ o.1 = "anvavāruddha" ∧
        t.2.2 = none ∧ o.2.2 = none) ∨
     (x.actor ≠ cow x ∧ t.1 = .object ∧ o.1 = "anvavārodhi" ∧
       ∃ n y, Nominal.Numbered x.count n ∧
        (.instr,n) ∈ Paradigm.analyze "gopālaka" .masc y ∧
        t.2.2 = some (.instr,n) ∧ o.2.2 = some y))

-- connects: Panini.Derivation.PassiveStems | Panini.Whole.Arguments | complete | The controller whose history blocks or permits ciṇ also fixes the expressed slot and all remaining case obligations.
-- connects: Panini.Whole.FriendStem | Panini.Derivation.CaseRealization | complete | The cow has the singular strong grade independently of the instrumental number of any external agents.
theorem complete (x : Input) (t : Trace) (o : Text) :
    (t,o) ∈ run x ↔ Reading x t o := by
  rcases t with ⟨r,c,b⟩
  rcases o with ⟨v,w,z⟩
  rw [run,verbs_eq]
  by_cases h : x.actor = cow x
  · rw [if_pos h]
    split
    · rename_i ok
      have a : Transfer x := ⟨h,ok.1,ok.2.1,(same x.study).mp ok.2.2⟩
      simp [subject_eq,Reading,a,h,and_comm,and_left_comm,and_assoc]
    · rename_i bad
      have a : ¬ Transfer x := fun q =>
        bad ⟨q.2.1,q.2.2.1,(same x.study).mpr q.2.2.2⟩
      simp [Reading,a,h]
  · have a : ¬ Transfer x := fun q => h q.1
    simp only [if_neg h,List.flatMap_singleton,subject_eq,reduceCtorEq,if_false,
      List.mem_map,Prod.exists,herders_iff,Prod.mk.injEq,Reading,a,false_and,false_or,
      h,ne_eq,not_false_eq_true,true_and]
    constructor
    · rintro ⟨_,n,y,⟨hn,hw,rfl⟩,⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
      exact ⟨rfl,rfl,rfl,rfl,n,y,hn,hw,rfl,rfl⟩
    · rintro ⟨rfl,rfl,rfl,rfl,n,y,hn,hw,rfl,rfl⟩
      exact ⟨.instr,n,y,⟨hn,hw,rfl⟩,⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

def keeper : Count → String
  | .sg => "gopālakena"
  | .du => "gopālakābhyām"
  | .pl => "gopālakaiḥ"

theorem herders_eq (x : Input) : herders x .object =
    (number? x.count).toList.map fun n => ((.instr,n),keeper n) := by
  have base : Integration.Retroflex.base? "gopālaka" = some "gopālak" := by decide
  rw [herders,CaseRealization.generate,base]
  cases number? x.count with
  | none => rfl
  | some n =>
    simp only [rows_eq,if_neg (distinct x)]
    cases n <;> rfl

def alone : Trace × Text := ((.agent,.nom,none),("anvavāruddha","gauḥ",none))

def accompanied (n : Count) : Trace × Text :=
  ((.object,.nom,some (.instr,n)),("anvavārodhi","gauḥ",some (keeper n)))

theorem result (x : Input) :
    run x = if x.actor = cow x then
      (if x.count = 1 ∧ x.study.priorRole = .patient ∧ x.study.prior = x.study.now
        then [alone] else [])
      else (number? x.count).toList.map accompanied := by
  rw [run,verbs_eq]
  split
  · split
    · simp only [List.flatMap_singleton,subject_eq,if_true,alone]
    · rfl
  · simp only [List.flatMap_singleton,subject_eq,reduceCtorEq,if_false,herders_eq]
    cases number? x.count <;> rfl

theorem progress (x : Input) : Domain x ↔ ∃ t o, Reading x t o := by
  simp only [← complete,result]
  split
  · rename_i h
    simp only [Domain,Transfer,h,ne_eq,not_true_eq_false,false_and,or_false,true_and,
      same, cow]
    split <;> simp_all [alone]
  · rename_i h
    have a : ¬ Transfer x := fun q => h q.1
    cases hn : number? x.count with
    | none => simp [Domain,a,(count_iff x.count).1.mp hn]
    | some n =>
      have pos : 0 < x.count := Nat.pos_of_ne_zero fun zero => by
        rw [(count_iff x.count).1.mpr zero] at hn
        contradiction
      simp [Domain,a,h,pos,accompanied]

def grammar : Pass Input Trace Text where
  accepts := Domain
  allows := Reading
  run := run
  checked := complete
  progress := progress

/-- Two finite role tests, one selected luṅ, seven case trials per
overt nominal and finite inflection with no return to a prior stage. -/
theorem bound (x : Input) : (run x).length ≤ 1 := by
  rw [result]
  split
  · split <;> decide
  · cases number? x.count <;> simp

/-- The inverse paradigm alone leaves three possible dual labels.
The passive and its actual channel retain just the instrumental. -/
theorem dual (x : Input) (h : x.actor ≠ cow x) (k : x.count = 2) :
    Paradigm.analyze "gopālaka" .masc "gopālakābhyām" =
        [(.instr,.du),(.dat,.du),(.abl,.du)] ∧
      run x = [accompanied .du] := by
  constructor
  · apply Paradigm.analyze_exact (base := "gopālak") (c := .instr) (n := .du)
    · decide
    · decide
  · rw [result,if_neg h,k]
    rfl

/-- Use a single shared opaque comparison label for the obstruction. -/
def sample : Input := ⟨⟨.patient,⟨8,.remove⟩,⟨8,.remove⟩,none⟩,8,1⟩

theorem attested :
    run sample = [((.agent,.nom,none),("anvavāruddha","gauḥ",none))] ∧
    run {sample with actor := 9} =
      [((.object,.nom,some (.instr,.sg)),("anvavārodhi","gauḥ",some "gopālakena"))] := by
  simp only [result]
  exact ⟨rfl,rfl⟩

theorem controls :
    run {sample with study.priorRole := .tool} = [] ∧
    run {sample with study.prior.participant := 7} = [] ∧
    run {sample with count := 2} = [] ∧
    run {sample with actor := 9,count := 0} = [] ∧
    run {sample with actor := 9,count := 3} = [accompanied .pl] := by
  simp only [result]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.PassiveWitness
