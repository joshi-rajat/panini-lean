import Panini.Certified.ConsonantChoice
import Panini.Certified.ClusterChanges
import Panini.Certified.CaseOptions
import Panini.Whole.Instigation
import Panini.Whole.Cases
import Panini.Whole.Nominal

/-!
# A transaction, a niṣṭhā contact and the case of the resulting noun

The two neuter lexical uses are the debt in ṛṇaṃ dhārayati and the
truth in ṛtaṃ vakṣyāmi. In the exchange reading we check a receipt
against an undertaking to return something **later**, with the same
transaction identifier and reversed parties. This works from either
party's perspective. A failed transaction has no fallback to truth.
We admit both ṛ roots for debt and restrict the truth control to ṛ gatau.
We assume the supplied root analysis and a simple direct participial
contact without iṭ. Only kta survives. There are no preverbs or compounds.

We take these nouns as objects, or take a debt as the expressed cause
of a result. The latter use projects the contrast of 2.3.24 onto the
debt noun itself. The commentary illustrates it with amounts. In the
causal use the only possible agent status of this noun arises from
instigating the specified independent actor. The input supplies the
whole relevant graph, ordinary productive factors and prior expressions.
We restrict kāraka cases to the unexpressed use. Nominal count is an
independent positive cardinal, for several debts one shared reading
and uniform terms are assumed. Only the ordinary unaccented neuter
a-paradigm at pause is requested, with no other competing case grounds.

This factors a lexical stipulation into the dental contact and its
same-word realization. The case choice sees the transaction reading
directly. No earlier rule reads back a later Tripādī spelling.

Kāśikā and Nyāsa on the two roots and deferred exchange, and Kāśikā
on ṛ as a trigger under the r-śruti interpretation
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.60.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.1.htm
The object, ordinary causal instrumental, the debt exception and the
retained agent instrumental follow the Kāśikā and Nyāsa at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.2.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.23.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.24.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.55.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.18.htm
-/

namespace Panini.Whole.DebtStem
open Batch Certified Integration
open B063 (Case Count)
open ConsonantChoice (Radical Ending)
open CaseAssignment (Role Unexpressed)

inductive Sense where
  | exchange | truth
  deriving DecidableEq

inductive Frame where
  | object | factor (relation : CaseOptions.Construal)
  deriving DecidableEq

structure Transfer where
  token : Nat
  giver : Nat
  receiver : Nat
  time : Nat

structure Input where
  root : Radical
  ending : Ending := .kta
  sense : Sense
  receipts : List Transfer := []
  due : List Transfer := []
  event : Instigation.Event
  frame : Frame := .object
  productive : List Nat := []
  prior : List CaseAssignment.Expression := []
  count : Nat := 1

/-- The focus of the nominal construction identifies the same exchange
in both lists. The date of the actual repayment is immaterial. -/
def Deferred (x : Input) :=
  ∃ r ∈ x.receipts, ∃ p ∈ x.due,
    r.token = x.event.mover ∧ p.token = x.event.mover ∧
    r.giver ≠ r.receiver ∧ p.giver = r.receiver ∧ p.receiver = r.giver ∧ r.time < p.time

def later (x : Input) :=
  x.receipts.any fun r =>
    r.token == x.event.mover && r.giver != r.receiver &&
    x.due.any fun p =>
      p.token == r.token && p.giver == r.receiver && p.receiver == r.giver &&
        decide (r.time < p.time)

theorem later_iff (x : Input) : later x = true ↔ Deferred x := by
  simp only [later,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,
    decide_eq_true_eq,Deferred]
  constructor
  · rintro ⟨r,hr,⟨e,d⟩,p,hp,⟨⟨g,a⟩,b⟩,t⟩
    exact ⟨r,hr,p,hp,e,g.trans e,d,a,b,t⟩
  · rintro ⟨r,hr,p,hp,e,g,d,a,b,t⟩
    exact ⟨r,hr,⟨e,d⟩,p,hp,⟨⟨g.trans e.symm,a⟩,b⟩,t⟩

inductive Dental where
  | n | t
  deriving DecidableEq

def head : Sense → Dental
  | .exchange => .n
  | .truth => .t

def citation : Sense → String
  | .exchange => "ṛṇa"
  | .truth => "ṛta"

def span (d : Dental) : ClusterChanges.Local :=
  let w := ClusterChanges.propose (ClusterChanges.lit .«ṛ») []
  ⟨{w with target := ClusterChanges.lit (if d = .n then .n else .t)},0,0⟩

def spell (d : Dental) : String :=
  let c := if ClusterChanges.adjacent (span d) then 'ṇ' else if d = .n then 'n' else 't'
  String.mk ['ṛ',c,'a']

theorem retro_iff (d : Dental) : ClusterChanges.adjacent (span d) = true ↔ d = .n := by
  rw [ClusterChanges.exactAdjacent.iff_spec]
  cases d <;> simp [ClusterChanges.AdjacentSpec,ClusterChanges.Cause,span,
    ClusterChanges.propose,ClusterChanges.lit,ClusterChanges.base]
  all_goals decide

theorem contact (s : Sense) : spell (head s) = citation s := by
  simp only [spell,retro_iff]
  cases s <;> rfl

def Debt (x : Input) :=
  (x.root = .rMotion ∨ x.root = .rAttain) ∧ x.ending = .kta ∧ Deferred x

def Truth (x : Input) := x.root = .rMotion ∧ x.ending = .kta

def Lexical (x : Input) :=
  match x.sense with
  | .exchange => Debt x
  | .truth => Truth x

def nasal (x : Input) :=
  ConsonantChoice.debt
    {root := x.root, ending := x.ending,
     deferredDebt := x.sense == .exchange && later x, out := spell .n}

def select (x : Input) : Option Dental :=
  if nasal x then some .n
  else if x.sense == .truth && x.root == .rMotion && x.ending == .kta then some .t
  else none

theorem nasal_iff (x : Input) : nasal x = true ↔ x.sense = .exchange ∧ Debt x := by
  have h : spell .n = "ṛṇa" := contact .exchange
  simp only [nasal,ConsonantChoice.exactDebt.iff_spec,ConsonantChoice.DebtSpec,
    Bool.and_eq_true,beq_iff_eq,later_iff,h,and_true,Debt]
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨c,a,b,d⟩,fun ⟨c,a,b,d⟩ => ⟨a,b,c,d⟩⟩

private theorem branch {α : Type} (q : Bool) (a b : Option α) (d : α) :
    (if q then a else b) = some d ↔
      (q = true ∧ a = some d) ∨ (¬q = true ∧ b = some d) := by
  cases q <;> simp

-- connects: Panini.Certified.ConsonantChoice | Panini.Certified.ClusterChanges | stem_iff | The exchange witnesses license dental n with its actual retroflex realization. Truth keeps t.
theorem stem_iff (x : Input) (d : Dental) :
    select x = some d ↔ Lexical x ∧ d = head x.sense ∧ spell d = citation x.sense := by
  have e : select x = some d ↔ Lexical x ∧ d = head x.sense := by
    have t : (x.sense == .truth && x.root == .rMotion && x.ending == .kta) = true ↔
        x.sense = .truth ∧ Truth x := by simp [Truth,and_assoc]
    simp only [select,branch,nasal_iff,t,Lexical]
    cases s : x.sense
    · by_cases k : Debt x <;> simp [head,k,eq_comm (a := d)]
    · by_cases k : Truth x <;> simp [head,k,eq_comm (a := d)]
  rw [e]
  exact ⟨fun ⟨k,h⟩ => ⟨k,h,h ▸ contact x.sense⟩,fun ⟨k,h,_⟩ => ⟨k,h⟩⟩

/-! ## Which numbered case can the same referent bear? -/

def Agent (x : Input) :=
  Relations.Principal x.event.base.prior x.event.base.person ∧ Instigation.Relates x.event

def instigator (x : Input) := Instigation.agent.proposes x.event .agent

theorem agent_iff (x : Input) : instigator x = true ↔ Agent x := by
  rw [instigator,Instigation.agent.correct]
  change (_ ∧ _ ∧ (CaseAssignment.Role.agent = .agent)) ↔ _
  simp [Agent]

def argument (x : Input) (r : Role) : CaseAssignment.Argument :=
  ⟨⟨x.event.base.token,x.event.mover,r⟩,x.prior⟩

def Pending (x : Input) (r : Role) := Unexpressed (argument x r)

def factor (x : Input) (k : CaseOptions.Construal) : CaseOptions.Factor :=
  {nominal := x.event.mover, productive := x.productive, relation := k,
   kind := if x.sense = .exchange then .debt else .other,
   agents := if instigator x then [x.event.mover] else [], gender := .neuter}

def Reason (x : Input) (k : CaseOptions.Construal) :=
  x.sense = .exchange ∧ x.event.mover ∈ x.productive ∧ k = .causation

def Row (x : Input) (c : Case) : Prop :=
  match x.frame with
  | .object => Pending x .object ∧ c = .acc
  | .factor k => Reason x k ∧
      ((¬Agent x ∧ c = .abl) ∨ (Agent x ∧ Pending x .agent ∧ c = .instr))

def Scope (x : Input) : Prop :=
  match x.frame with
  | .object => Pending x .object
  | .factor k => Reason x k ∧ (Agent x → Pending x .agent)

def oblique (x : Input) (n : Count) (k : CaseOptions.Construal) : Option Case :=
  let f := factor x k
  if CaseOptions.debt (Cases.canonical f n .abl) then some .abl
  else if x.sense == .exchange && CaseOptions.cause f && instigator x &&
      CaseAssignment.assign [.agent,.instrument] .instr
        (Cases.canonical (argument x .agent) n .instr) then some .instr
  else none

def choose (x : Input) (n : Count) : Option Case :=
  match x.frame with
  | .object =>
    if CaseAssignment.assign [.object] .acc (Cases.canonical (argument x .object) n .acc)
    then some .acc else none
  | .factor k => oblique x n k

-- connects: Panini.Whole.Instigation | Panini.Certified.CaseOptions | exception_iff | A prompt to this action's independent actor can defeat the non-agent debt condition.
theorem exception_iff (x : Input) (n : Count) (k : CaseOptions.Construal) :
    CaseOptions.debt (Cases.canonical (factor x k) n .abl) = true ↔
      Reason x k ∧ ¬Agent x := by
  rw [CaseOptions.exactDebt.iff_spec]
  by_cases a : Agent x <;> cases e : x.sense <;>
    simp [CaseOptions.debtSpec,CaseOptions.Cause,Cases.reads_iff,Cases.canonical,
      factor,agent_iff,a,e,Reason,CaseAssignment.Reads,B063.readSupIff]

theorem agent_case_iff (x : Input) (n : Count) (k : CaseOptions.Construal) :
    (x.sense == .exchange && CaseOptions.cause (factor x k) && instigator x &&
      CaseAssignment.assign [.agent,.instrument] .instr
        (Cases.canonical (argument x .agent) n .instr)) = true ↔
      Reason x k ∧ Agent x ∧ Pending x .agent := by
  simp only [Bool.and_eq_true,beq_iff_eq,CaseAssignment.exactMeans.iff_spec,
    CaseAssignment.meansSpec,Cases.reads_iff,agent_iff,CaseOptions.cause,
    List.contains_iff_mem,factor,argument,Reason,Pending,and_true,true_or]
  simp [Cases.canonical,and_assoc]

-- connects: Panini.Certified.CaseOptions | Panini.Certified.CaseAssignment | choose_iff | A causal debt receives ablative except on the agent reading, where the prior-expression test applies to the instrumental.
theorem choose_iff (x : Input) (n : Count) (c : Case) : choose x n = some c ↔ Row x c := by
  cases f : x.frame with
  | object =>
    have h : CaseAssignment.assign [.object] .acc
        (Cases.canonical (argument x .object) n .acc) = true ↔ Pending x .object := by
      rw [CaseAssignment.exactObject.iff_spec,CaseAssignment.objectSpec,Cases.reads_iff]
      exact ⟨fun p => p.1,fun p => ⟨p,rfl,rfl⟩⟩
    simp only [choose,Row,f,branch,h]
    by_cases p : Pending x .object <;> simp [p,eq_comm (a := c)]
  | factor k =>
    simp only [choose,Row,f,oblique,branch,exception_iff,agent_case_iff]
    by_cases r : Reason x k <;> by_cases a : Agent x <;> by_cases p : Pending x .agent <;>
      simp [r,a,p,eq_comm (a := c)]

/-- On the ordinary cause branch the independent instrumental proposal
exists, yet cannot survive the more specific prescription. -/
theorem displaced (x : Input) (n : Count) (k : CaseOptions.Construal)
    (f : x.frame = .factor k) (r : Reason x k) (a : ¬Agent x) :
    CaseOptions.causal (Cases.canonical (factor x k) n .instr) = true ∧
    choose x n = some .abl ∧ choose x n ≠ some .instr := by
  have e := (choose_iff x n .abl).mpr (by simp [Row,f,r,a])
  refine ⟨(CaseOptions.exactCausal.iff_spec _).mpr ?_,e,by simp [e]⟩
  exact ⟨r.2,(Cases.reads_iff _ _ _ _).mpr rfl⟩

theorem scope_iff (x : Input) : Scope x ↔ ∃ c, Row x c := by
  cases f : x.frame with
  | object => simp [Scope,Row,f]
  | factor k =>
    by_cases a : Agent x <;> simp [Scope,Row,f,a,and_assoc]

/-! ## A single path into ordinary neuter inflection -/

abbrev Decision := Dental × Count × Case

def intended (x : Input) (c : Case) : Nominal.Request :=
  ⟨citation x.sense,.neuter,c,x.count⟩

def prepare (x : Input) : Option (Decision × Nominal.Request) := do
  let d ← select x
  let n ← NumberCase.number? x.count
  let c ← choose x n
  return ((d,n,c),⟨spell d,.neuter,c,x.count⟩)

def Domain (x : Input) := Lexical x ∧ 0 < x.count ∧ Scope x

def Admits (x : Input) (z : Decision) (m : Nominal.Request) :=
  Lexical x ∧ z.1 = head x.sense ∧ Nominal.Numbered x.count z.2.1 ∧
    Row x z.2.2 ∧ m = intended x z.2.2

theorem prepare_iff (x : Input) (z : Decision) (m : Nominal.Request) :
    prepare x = some (z,m) ↔ Admits x z m := by
  rcases z with ⟨d,n,c⟩
  simp only [prepare,Option.bind_eq_bind,Option.bind_eq_some,
    pure,Option.some.injEq,Prod.mk.injEq,stem_iff,Nominal.column,choose_iff,Admits]
  constructor
  · rintro ⟨_,⟨l,h,s⟩,_,k,_,r,⟨rfl,rfl,rfl⟩,rfl⟩
    exact ⟨l,h,k,r,by simp [intended,s]⟩
  · rintro ⟨l,h,k,r,rfl⟩
    refine ⟨d,⟨l,h,?_⟩,n,k,c,r,⟨rfl,rfl,rfl⟩,?_⟩ <;> simp [h,contact,intended]

def selection : Pass Input Decision Nominal.Request where
  accepts := Domain
  allows := Admits
  run x := (prepare x).toList
  checked x z m := by
    rw [Option.mem_toList,Option.mem_def,prepare_iff]
  progress x := by
    rw [Domain,Alternating.has_number,scope_iff]
    constructor
    · rintro ⟨l,⟨n,k⟩,c,r⟩
      exact ⟨(head x.sense,n,c),intended x c,l,rfl,k,r,rfl⟩
    · rintro ⟨⟨_,n,c⟩,_,l,_,k,r,_⟩
      exact ⟨l,⟨n,k⟩,c,r⟩

theorem supported (s : Sense) : ∃ b, Nominal.BaseOf (citation s) b := by
  refine ⟨(citation s).dropRight 1,?_⟩
  rw [← Nominal.parse_iff]
  cases s <;> decide

theorem safe : selection.Feeds (Nominal.grammar false) := by
  rintro x z m h
  change Admits x z m at h
  obtain ⟨_,_,n,_,rfl⟩ := h
  exact ⟨supported x.sense,(Alternating.has_number _).mpr ⟨_,n⟩⟩

def grammar := selection.chain (Nominal.grammar false) safe

-- connects: Panini.Certified.ConsonantChoice | Panini.Whole.Nominal | sound_complete | Carry the spelling selected from the deferred exchange or truth reading and its case into the full inflection history.
theorem sound_complete (x : Input) (z : Decision) (m : Nominal.Request)
    (h : Nominal.History) (w : String) :
    ((z,m,h),w) ∈ grammar.run x ↔ Admits x z m ∧ Nominal.Licenses m h w :=
  grammar.checked x (z,m,h) w

theorem progress (x : Input) : grammar.run x ≠ [] ↔ Domain x :=
  (grammar.productive x).symm

theorem continues (x : Input) (n : Count) (c : Case) (l : Lexical x)
    (k : Nominal.Numbered x.count n) (r : Row x c) :
    ∃ h w, (((head x.sense,n,c),intended x c,h),w) ∈ grammar.run x :=
  selection.continues _ safe ((selection.checked x (head x.sense,n,c) _).mpr
    ⟨l,rfl,k,r,rfl⟩)

/-- An inverse check against the independent paradigm. No dental
proposal, intermediate request or nominal history appears on the right. -/
theorem word_iff (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Lexical x ∧ ∃ n c, Nominal.Numbered x.count n ∧ Row x c ∧
      (c,n) ∈ Grammar.Paradigm.analyze (citation x.sense) .neuter w := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨⟨d,n,c⟩,m,h⟩,p⟩
    change Admits x (d,n,c) m ∧ Nominal.Licenses m h w at p
    obtain ⟨⟨l,_,k,r,rfl⟩,v⟩ := p
    obtain ⟨j,u,t⟩ := (Nominal.inverse _ _).mp ⟨h,v⟩
    obtain rfl := Construction.number_unique k u
    exact ⟨l,n,c,k,r,t⟩
  · rintro ⟨l,n,c,k,r,t⟩
    obtain ⟨h,v⟩ := (Nominal.inverse (intended x c) w).mpr ⟨n,k,t⟩
    exact ⟨((head x.sense,n,c),intended x c,h),⟨l,rfl,k,r,rfl⟩,v⟩

/-- The receipt, role and expression searches recurse on finite lists.
One optional handoff feeds a terminating nominal pass. Only a singular
ablative can return two pause realizations. -/
theorem bound (x : Input) : (grammar.run x).length ≤ 2 := by
  rw [← List.length_map (f := Prod.snd),← Pass.outputs,grammar,Pass.outputs_chain]
  change (((prepare x).toList.map Prod.snd).flatMap _).length ≤ 2
  cases e : prepare x with
  | none => simp
  | some p =>
    rcases p with ⟨z,m⟩
    obtain ⟨_,_,n,_,rfl⟩ := (prepare_iff x z m).mp e
    obtain ⟨b,s⟩ := supported x.sense
    simp only [Option.toList_some,List.map_cons,List.map_nil,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,Pass.outputs,List.length_map]
    rw [Nominal.multiplicity false _ b z.2.1 s n]
    split <;> decide

def loan : Input :=
  {root := .rMotion, sense := .exchange,
   receipts := [⟨4,1,2,3⟩], due := [⟨4,2,1,7⟩],
   event := ⟨{token := 9,prior := ⟨[1,2],[(1,2)],[],[]⟩,person := 1},
      4,[(4,.action 9),(1,.action 9)],[]⟩, productive := [4]}

def reason : Input := {loan with frame := .factor .causation}

def prompted : Input := {reason with event.incentives := [(4,1)]}

theorem senses :
    grammar.outputs loan = ["ṛṇam"] ∧
    grammar.outputs {loan with root := .rAttain} = ["ṛṇam"] ∧
    grammar.outputs {loan with sense := .truth} = ["ṛtam"] ∧
    grammar.outputs {loan with count := 3} = ["ṛṇāni"] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem semantic_controls :
    grammar.outputs {loan with due := [⟨4,2,1,3⟩]} = [] ∧
    grammar.outputs {loan with due := [⟨5,2,1,7⟩]} = [] ∧
    grammar.outputs {loan with due := [⟨4,1,2,7⟩]} = [] ∧
    grammar.outputs {loan with ending := .ktavatu} = [] ∧
    grammar.outputs {loan with root := .other} = [] ∧
    grammar.outputs {loan with count := 0} = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem causal_controls :
    grammar.outputs reason = ["ṛṇāt","ṛṇād"] ∧
    grammar.outputs prompted = ["ṛṇena"] ∧
    grammar.outputs {prompted with event.incentives := [(4,2)]} = ["ṛṇāt","ṛṇād"] ∧
    grammar.outputs {prompted with prior := [⟨⟨9,4,.agent⟩,some .ting⟩]} = [] ∧
    grammar.outputs {prompted with prior := [⟨⟨8,4,.agent⟩,some .ting⟩]} = ["ṛṇena"] ∧
    grammar.outputs {reason with frame := .factor .purpose} = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem dual_contrast :
    choose reason .du = some .abl ∧ choose prompted .du = some .instr ∧
    grammar.outputs {reason with count := 2} = ["ṛṇābhyām"] ∧
    grammar.outputs {prompted with count := 2} = ["ṛṇābhyām"] :=
  ⟨rfl,rfl,rfl,rfl⟩

end Panini.Whole.DebtStem
