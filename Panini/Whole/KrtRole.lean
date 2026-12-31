import Panini.Certified.VerbScopes
import Panini.Whole.Coarguments

/-!
# Which role has the suffix already expressed?

One analysed predicate, one agent and at most one intended object. The
frame fixes the lexical analysis and the introducing prescription. We
resolve the denotation, record its expression on the corresponding slot,
then compute the remaining cases and actual isolated dependent words.
In particular, eligibility for a locus reading does not itself restore
two genitives. The selected reading must actually denote the place.

Sources for the interpretation, alongside the imported certificates:
* [Kāśikā and Nyāsa 3.4.67](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.67.htm)
  supply a missing role in the introducing clause.
* [Kāśikā and Nyāsa 3.4.76](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.76.htm)
  retain earlier options but ingestion alone adds no agent reading.
* [Nyāsa 2.3.68](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.68.htm)
  distinguishes the place of eating from other readings of the same kta.
* [Kāśikā and Nyāsa 2.3.71](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.71.htm)
  contrast optional agent genitive with obligatory object genitive for
  agentive geya.

The input supplies the suffix class, time of prescription, lexical key,
sense features, citation and upapada where needed, open gaṇa evidence
and prior expressions. This is conditional on a licit head formation.
Ordinary heads exclude the special classes handled separately, lakāra
substitutes, ki, kin, ukañ, ktavatu, the tṛn group, tosun and kasun.
The 2.3.69 tests retained are short-u ending, indeclinability, kta and
khal meaning. Ordinary aka and in also carry 2.3.70 provenance.
Only the two participant dependencies are projected. Other denotations
can occur but do not discharge either of these slots. No ditransitives,
additional construction-specific case grounds, head inflection or
junction phonology. The finite arm is an ordinary-case control.

Termination: filter eight possible denotations, check seven case rows
for a selected slot, then call the total nominal grammar at its selected
number. Auxiliary scans are structural on finite input lists.
-/

namespace Panini.Whole.KrtRole

open Batch Certified Grammar
open Absolutives (Denoted Valency Verb Assignment Phase GiftSuffix)
open CaseAssignment (Slot Expression Unexpressed)
open B063 (Case Count)

inductive Time where
  | past | present | other
  deriving DecidableEq

inductive Family where
  | ordinary (id : Nat) (specified : Option Denoted) (tag : Dependent.Extra)
      (origin : Genitives.Domain)
  | krtya (id : Nat)
  | kta (time : Time)
  | khal (id : Nat)
  | gift (suffix : GiftSuffix)
  | unadi (id : Nat)
  | finite (mode : Absolutives.Mode)
  deriving DecidableEq

structure Frame where
  family : Family
  verb : Verb
  stem : String
  valency : Valency
  event : Nat
  actor : Nat
  patient : Nat
  motion : Bool := false
  ingestion : Bool := false
  phase : Phase := .other
  companion : Option String := none
  guest : Bool := false
  arghaDue : Bool := false
  entries : List VerbScopes.Entry := []
  -- Effective suffix after markers, in normal order.
  ending : List Char := []
  indeclinable : Bool := false
  prior : List Expression := []

def query (i : Frame) (d : Denoted) (a : Absolutives.Affix)
    (p : Option Denoted := none) (t : Time := .other) : Assignment :=
  { affix := a, result := d, prescribed := p, valency := i.valency,
    root := i.verb.key, motion := i.motion, ingestion := i.ingestion,
    focus := i.phase, past := t == .past }

/-- Special prescriptions are exhaustive within their branch.
In particular failure of a lexical test cannot reopen 3.4.67. -/
def propose (i : Frame) (d : Denoted) :=
  match i.family with
  | .ordinary n p _ _ =>
    (p == some d) || Absolutives.fills (query i d (.otherKrt n) p)
  | .krtya n =>
    let q := query i d (.krtya n)
    Absolutives.exclusive q || Absolutives.seven ⟨q,i.verb.pre,i.stem⟩
  | .kta t =>
    let q := query i d .kta none t
    Absolutives.exclusive q || Absolutives.initial q ||
      Absolutives.ktaAgent q || Absolutives.locus q
  | .khal n => Absolutives.exclusive (query i d (.khalSense n))
  | .gift s => Absolutives.giftTest
      ⟨i.verb,i.companion,i.guest,i.arghaDue,(i.stem,s,d)⟩
  | .unadi n =>
    let q := query i d (.unadi n)
    Absolutives.unadi q || VerbScopes.exception ⟨i.stem,i.entries,q⟩
  | .finite m => Absolutives.finite (query i d (.lakara m))

def inventory : List Denoted :=
  [.action,.agent,.object,.instrument,.recipient,.source,.locus,.other]

def roles (i : Frame) :=
  inventory.filter fun d =>
    (d != .object || i.valency == .objectIntended) && propose i d

/-! Semantic evidence without the overlapping operational grants. -/

def Passive (i : Frame) (d : Denoted) :=
  (i.valency = .objectIntended ∧ d = .object) ∨
  (i.valency ≠ .objectIntended ∧ d = .action)

def Exceptional (i : Frame) :=
  (i.verb.key = .bhu ∧ i.verb.pre = [] ∧ i.stem = "bhavya") ∨
  (i.verb.key = .gai ∧ i.verb.pre = [] ∧ i.stem = "geya") ∨
  (i.verb.key = .vac ∧ i.verb.pre = ["pra"] ∧ i.stem = "pravacanīya") ∨
  (i.verb.key = .stha ∧ i.verb.pre = ["upa"] ∧ i.stem = "upasthānīya") ∨
  (i.verb.key = .jan ∧ i.verb.pre = [] ∧ i.stem = "janya") ∨
  (i.verb.key = .plu ∧ i.verb.pre = ["ā"] ∧ i.stem = "āplāvya") ∨
  (i.verb.key = .pat ∧ i.verb.pre = ["ā"] ∧ i.stem = "āpātya")

def AgentKta (i : Frame) (t : Time) :=
  (i.phase = .beginning ∧ t = .past) ∨ i.motion = true ∨
  i.valency = .intransitive ∨ i.verb.key = .shlish ∨ i.verb.key = .shing ∨
  i.verb.key = .stha ∨ i.verb.key = .sit ∨ i.verb.key = .vas ∨
  i.verb.key = .jan ∨ i.verb.key = .ruh ∨ i.verb.key = .jiryati

def PlaceKta (i : Frame) :=
  i.valency = .intransitive ∨ i.motion = true ∨ i.ingestion = true

def Reading (i : Frame) (d : Denoted) : Prop :=
  match i.family with
  | .ordinary _ p _ _ => p = some d ∨ (p = none ∧ d = .agent)
  | .krtya _ => Passive i d ∨ (Exceptional i ∧ d = .agent)
  | .kta t => Passive i d ∨ (d = .agent ∧ AgentKta i t) ∨ (d = .locus ∧ PlaceKta i)
  | .khal _ => Passive i d
  | .gift s =>
    i.verb.pre = [] ∧ d = .recipient ∧
    ((i.verb.key = .dashGive ∧ i.companion = none ∧ i.stem = "dāśa" ∧ s = .ac) ∨
     (i.verb.key = .han ∧ i.companion = some "go" ∧ i.guest = true ∧
       i.arghaDue = true ∧ i.stem = "goghna" ∧ s = .tak))
  | .unadi n =>
    d = .agent ∨ d = .object ∨ d = .instrument ∨ d = .locus ∨
    (d = .source ∧ (VerbScopes.Cited i.stem ∨ ⟨44,i.stem,n⟩ ∈ i.entries))
  | .finite _ => d = .agent ∨ Passive i d

def Meaning (i : Frame) (d : Denoted) :=
  (d = .object → i.valency = .objectIntended) ∧ Reading i d

theorem passive (i : Frame) (d : Denoted) (a : Absolutives.Affix)
    (p : Option Denoted) (t : Time) :
    Absolutives.Passive (query i d a p t) ↔ Passive i d := by
  cases h : i.valency <;> simp [Absolutives.Passive,query,h,Passive]

private theorem merge (p a b e l r : Prop) :
    (((p ∨ (b ∧ (a ∨ p))) ∨ (e ∧ (a ∨ p))) ∨
      (l ∧ (r ∨ p ∨ (a ∧ (b ∨ e))))) ↔
      p ∨ (a ∧ (b ∨ e)) ∨ (r ∧ l) := by
  by_cases hp : p
  · simp [hp]
  by_cases ha : a <;> by_cases hb : b <;> by_cases he : e <;>
    simp [hp,ha,hb,he,and_comm]

theorem proposal (i : Frame) (d : Denoted) : propose i d = true ↔ Reading i d := by
  cases h : i.family with
  | ordinary n p e o =>
    simp [propose,Reading,h,Absolutives.exactDefault.iff_spec,Absolutives.FillsSpec,
      Absolutives.Krt,query]
  | krtya n =>
    simp only [propose,Reading,h,Bool.or_eq_true,Absolutives.exactExclusive.iff_spec,
      Absolutives.exactSeven.iff_spec,Absolutives.SevenSpec,Absolutives.ExclusiveSpec,passive]
    by_cases hp : Passive i d <;> simp [query,Exceptional,hp]
  | kta t =>
    simp only [propose,Reading,h,Bool.or_eq_true,Absolutives.exactExclusive.iff_spec,
      Absolutives.exactInitial.iff_spec,Absolutives.exactKtaAgent.iff_spec,
      Absolutives.exactLocus.iff_spec,Absolutives.ExclusiveSpec,Absolutives.InitialSpec,
      Absolutives.KtaAgentSpec,Absolutives.LocusSpec,passive]
    simp [query]
    rw [← and_assoc (a := i.phase = .beginning) (b := t = .past)]
    exact merge (Passive i d) (d = .agent) (i.phase = .beginning ∧ t = .past)
      (Absolutives.Extended (query i d .kta none t)) (PlaceKta i) (d = .locus)
  | khal n =>
    simp only [propose,Reading,h,Absolutives.exactExclusive.iff_spec,
      Absolutives.ExclusiveSpec,passive]
    simp [query]
  | gift s => simp [propose,Reading,h,Absolutives.exactGift.iff_spec,Absolutives.GiftSpec]
  | unadi n =>
    simp [propose,Reading,h,Absolutives.exactUnadi.iff_spec,Absolutives.UnadiSpec,
      VerbScopes.exactSource.iff_spec,VerbScopes.ExceptionSpec,query,or_assoc]
  | finite m =>
    simp only [propose,Reading,h,Absolutives.exactFinite.iff_spec,
      Absolutives.FiniteSpec,passive]
    simp [query]

theorem roles_iff (i : Frame) (d : Denoted) : d ∈ roles i ↔ Meaning i d := by
  have hd : d ∈ inventory := by cases d <;> decide
  simp only [roles,List.mem_filter,hd,true_and,Bool.and_eq_true,Bool.or_eq_true,
    bne_iff_ne,beq_iff_eq,proposal,Meaning]
  by_cases h : d = .object <;> simp [h]

theorem unique (i : Frame) : (roles i).Nodup :=
  (show inventory.Nodup by decide).filter _

theorem bounded (i : Frame) : (roles i).length ≤ 8 :=
  List.length_filter_le _ _

/-! A shared expression history, including the newly selected reading. -/

inductive Seat where
  | actor | patient
  deriving DecidableEq

def Seat.denotes : Seat → Denoted
  | .actor => .agent
  | .patient => .object

def Seat.other : Seat → Seat
  | .actor => .patient
  | .patient => .actor

def slot (i : Frame) : Seat → Slot
  | .actor => ⟨i.event,i.actor,.agent⟩
  | .patient => ⟨i.event,i.patient,.object⟩

def Present (i : Frame) (s : Seat) := s = .actor ∨ i.valency = .objectIntended

def seats (i : Frame) :=
  if i.valency = .objectIntended then [Seat.actor,.patient] else [.actor]

theorem seats_iff (i : Frame) (s : Seat) : s ∈ seats i ↔ Present i s := by
  cases s <;> by_cases h : i.valency = .objectIntended <;> simp [seats,Present,h]

def verbal : Family → Bool
  | .finite _ => true
  | _ => false

def marks (i : Frame) (d : Denoted) : List Expression :=
  let channel := if verbal i.family then B024.Exponent.ting else .krt
  match d with
  | .agent => ⟨slot i .actor,some channel⟩ :: i.prior
  | .object => ⟨slot i .patient,some channel⟩ :: i.prior
  | _ => i.prior

def head (i : Frame) : CaseOptions.Head :=
  { affix := match i.family with
    | .kta _ => .kta
    | .krtya _ => .krtya
    | _ => .other
    reversed := i.ending.reverse
    root := "" -- No root-sensitive part of 2.3.69 in this fragment.
    indeclinable := i.indeclinable
    easeOrDifficulty := match i.family with
    | .khal _ => true
    | _ => false }

def origin : Family → Genitives.Domain
  | .ordinary _ _ _ o => o
  | .kta .present => .present
  | _ => .other

def extra : Family → Dependent.Extra
  | .ordinary _ _ e _ => e
  | _ => .none

def group (i : Frame) (d : Denoted) : Dependent.Group :=
  { head := head i, slots := (seats i).map (slot i), marks := marks i d,
    source := origin i.family, locus := d == .locus, extra := extra i.family }

def facts (i : Frame) (d : Denoted) (s : Seat) :=
  Dependent.focus (group i d) (slot i s)

/-- A direct condition on the old history and chosen denotation. -/
def Free (i : Frame) (d : Denoted) (s : Seat) :=
  d ≠ s.denotes ∧ Unexpressed ⟨slot i s,i.prior⟩

def Live (i : Frame) (d : Denoted) (s : Seat) := Present i s ∧ Free i d s

theorem expression (i : Frame) (d : Denoted) (s : Seat) :
    Unexpressed ⟨slot i s,marks i d⟩ ↔ Free i d s := by
  cases s <;> cases d <;> cases v : verbal i.family <;>
    simp [Free,Unexpressed,marks,slot,Seat.denotes,v]

theorem eligible (i : Frame) (d : Denoted) (s : Seat) :
    Dependent.Eligible (facts i d s) ↔ Free i d s := by
  refine (and_iff_left ?_).trans (expression i d s)
  cases s
  · exact .inl rfl
  · exact .inr rfl

theorem competes (i : Frame) (d : Denoted) (s : Seat) :
    Dependent.Competes (facts i d s) ↔ Live i d .patient := by
  simp only [Dependent.Competes,facts,Dependent.focus,group,List.mem_map,
    Live,← expression,← seats_iff]
  constructor
  · rintro ⟨_,⟨r,h,rfl⟩,k,u,_⟩
    cases r
    · contradiction
    · exact ⟨h,u⟩
  · rintro ⟨h,u⟩
    exact ⟨_,⟨.patient,h,rfl⟩,rfl,u,by cases s <;> rfl⟩

theorem priority (i : Frame) (d : Denoted) (s : Seat) :
    Dependent.Priority (facts i d s) ↔ (Live i d .patient → s = .patient) := by
  unfold Dependent.Priority
  rw [competes]
  cases s <;> simp [facts,Dependent.focus,slot]

theorem opposition (i : Frame) (d : Denoted) (s : Seat) :
    CaseOptions.Opposed (facts i d s).g ↔ Live i d s.other := by
  simp only [CaseOptions.Opposed,facts,Dependent.focus,group,List.mem_map,
    Live,← expression,← seats_iff]
  constructor
  · rintro ⟨_,⟨r,h,rfl⟩,_,u,k⟩
    cases s <;> cases r <;> simp [slot] at k <;> exact ⟨h,u⟩
  · rintro ⟨h,u⟩
    exact ⟨_,⟨s.other,h,rfl⟩,by cases s <;> rfl,u,by cases s <;> simp [Seat.other,slot]⟩

/-! Genitive entitlement on independent frame evidence. -/

def Restored (i : Frame) (d : Denoted) :=
  ∃ t, i.family = .kta t ∧ (t = .present ∨ d = .locus)

def OpenHead (i : Frame) :=
  (¬∃ xs, i.ending.reverse = 'u' :: xs) ∧ i.indeclinable ≠ true ∧
  match i.family with
  | .kta _ | .khal _ | .finite _ => False
  | .ordinary _ _ .aka t => t ≠ .future
  | .ordinary _ _ .inAffix t => t ≠ .future ∧ t ≠ .debt
  | _ => True

def Gerundive (i : Frame) := ∃ n, i.family = .krtya n

def Genitive (i : Frame) (d : Denoted) (s : Seat) :=
  Free i d s ∧ (Restored i d ∨
    (OpenHead i ∧ (Live i d .patient → s = .patient) ∧
      (Gerundive i → ¬Live i d s.other)))

theorem restored (i : Frame) (d : Denoted) (s : Seat) :
    Dependent.Restored (facts i d s) ↔ Restored i d := by
  rw [facts,Dependent.independent]
  cases h : i.family with
  | kta t => cases t <;> simp [Dependent.Independent,group,head,origin,h,Restored]
  | _ => simp [Dependent.Independent,group,head,h,Restored]

theorem special (i : Frame) (d : Denoted) (s : Seat) :
    Dependent.Special (facts i d s) ↔ Gerundive i := by
  cases h : i.family <;>
    simp [Dependent.Special,facts,Dependent.focus,group,head,h,Gerundive]

theorem fixed (i : Frame) : ¬CaseOptions.Varies (head i) := by
  cases h : i.family <;> simp [CaseOptions.Varies,head,h]

theorem ordinary (i : Frame) (d : Denoted) (s : Seat) (k : verbal i.family = false) :
    (¬CaseOptions.Prohibited (head i) ∧ ¬Dependent.Blocked (facts i d s)) ↔
      OpenHead i := by
  cases h : i.family with
  | ordinary n p e o =>
    cases e <;>
      simp [OpenHead,h,CaseOptions.Prohibited,head,Dependent.Blocked,Dependent.coarse,
        facts,Dependent.focus,group,origin,extra,not_or,and_assoc]
  | finite m => simp [h,verbal] at k
  | _ =>
    simp [OpenHead,h,CaseOptions.Prohibited,head,Dependent.Blocked,Dependent.coarse,
      facts,Dependent.focus,group,origin,extra,not_or]

theorem genitive (i : Frame) (d : Denoted) (s : Seat) (k : verbal i.family = false) :
    Dependent.Genitive (facts i d s) ↔ Genitive i d s := by
  simp only [Dependent.Genitive,Dependent.Survives,Genitive,eligible,restored,priority,
    special,opposition,show (facts i d s).g.head = head i from rfl, fixed,or_false]
  rw [← and_assoc (a := ¬CaseOptions.Prohibited (head i)), ordinary i d s k]

theorem fallback (i : Frame) (d : Denoted) (s : Seat) (k : verbal i.family = false) :
    Dependent.Fallback (facts i d s) ↔
      ¬Genitive i d s ∨ (Gerundive i ∧ s = .actor) := by
  have a : (facts i d s).g.argument.target.role = .agent ↔ s = .actor := by
    cases s <;> simp [facts,Dependent.focus,slot]
  rw [Dependent.Fallback,special,a,← genitive i d s k]
  constructor
  · rintro (h|h|⟨r,b⟩)
    · exact .inl h
    · exact .inr h
    · refine .inl fun g => ?_
      exact ((g.2.resolve_left r).1.resolve_right (fixed i)) b
  · exact Or.imp_right Or.inl

/-! Select whole case rows, carrying the same reading through inflection. -/

def Row (i : Frame) (d : Denoted) (s : Seat) (c : Case) :=
  (Genitive i d s ∧ c = .gen) ∨
  ((¬Genitive i d s ∨ (Gerundive i ∧ s = .actor)) ∧
    ((Free i d s ∧ c = Arguments.row (slot i s).role) ∨
      (¬Free i d s ∧ c = .nom)))

theorem nominal_row (i : Frame) (d : Denoted) (s : Seat) (c : Case)
    (k : verbal i.family = false) :
    Dependent.Row (facts i d s) c ↔ Row i d s c := by
  have u : Unexpressed (facts i d s).g.argument ↔ Free i d s := expression i d s
  rw [Dependent.Row,Row,genitive i d s k,fallback i d s k,u]
  rfl

theorem finite_row (i : Frame) (d : Denoted) (s : Seat) (c : Case)
    (n : Count) (k : verbal i.family = true) :
    Arguments.simple.plan.permits ⟨slot i s,marks i d⟩ n c ↔ Row i d s c := by
  have ng : ¬Genitive i d s := by
    cases h : i.family <;> simp [h,verbal] at k
    simp [Genitive,Restored,OpenHead,h]
  change Arguments.Prescribed (Cases.canonical _ _ _) ↔ _
  simp only [Arguments.Prescribed,Cases.reads_iff]
  simp only [Cases.canonical,expression,Row,ng,
    false_and,false_or,not_false_eq_true,true_or,true_and]

def select (i : Frame) (d : Denoted) (s : Seat) (n : B026.Count) :=
  if verbal i.family then
    Arguments.simple.plan.rows ⟨slot i s,marks i d⟩ n
  else Dependent.test.plan.rows (facts i d s) n

theorem select_iff (i : Frame) (d : Denoted) (s : Seat) (n : Count) (c : Case) :
    c ∈ select i d s (Roles.nominalCount n) ↔ Row i d s c := by
  cases k : verbal i.family
  · simp only [select,k,Bool.false_eq_true,↓reduceIte,Construction.exactRows,
      Dependent.row_iff,nominal_row i d s c k]
  · simp only [select,k,↓reduceIte,Construction.exactRows,finite_row i d s c n k]

def plan (d : Denoted) (s : Seat) : Construction Frame where
  rows i n := if s ∈ seats i then select i d s n else []
  permits i _ c := Present i s ∧ Row i d s c
  exactRows i n c := by
    by_cases h : s ∈ seats i <;> simp [h,← seats_iff,select_iff]

def choices (i : Frame) (s : Seat) (n : Count) :=
  (roles i).flatMap fun d =>
    ((plan d s).rows i (Roles.nominalCount n)).map fun c => (d,c)

def License (i : Frame) (d : Denoted) (s : Seat) (c : Case) :=
  Meaning i d ∧ Present i s ∧ Row i d s c

theorem choices_iff (i : Frame) (s : Seat) (n : Count) (d : Denoted) (c : Case) :
    (d,c) ∈ choices i s n ↔ License i d s c := by
  simp only [choices,List.mem_flatMap,List.mem_map,Prod.mk.injEq,Construction.exactRows,
    roles_iff,License]
  constructor
  · rintro ⟨_,m,_,p,rfl,rfl⟩
    exact ⟨m,p⟩
  · rintro ⟨m,p⟩
    exact ⟨d,m,c,p,rfl,rfl⟩

theorem genitive_iff (i : Frame) (s : Seat) (n : Count) (d : Denoted) :
    (d,.gen) ∈ choices i s n ↔ Meaning i d ∧ Present i s ∧ Genitive i d s := by
  simp [choices_iff,License,Row,Ne.symm (Dependent.no_default_genitive _)]

def histories (split : Bool) (i : Frame) (s : Seat) (entry : Nouns.Entry) (k : Nat) :=
  (roles i).flatMap fun d =>
    ((Nouns.grammar (plan d s) split).run ⟨i,entry,k⟩).map fun path => (d,path)

theorem histories_iff (split : Bool) (i : Frame) (s : Seat) (entry : Nouns.Entry) (k : Nat)
    (d : Denoted) (c : Case) (n : Count) (x : Nouns.Request) (h : Nouns.History) (w : String) :
    (d,((c,n),x,h),w) ∈ histories split i s entry k ↔
      License i d s c ∧ entry.Available ∧ Nominal.Numbered k n ∧
      x = ⟨entry,c,k⟩ ∧ Nouns.Legal x h w := by
  simp only [histories,List.mem_flatMap,List.mem_map,Prod.mk.injEq,roles_iff,License]
  constructor
  · rintro ⟨_,m,b,hb,rfl,rfl⟩
    obtain ⟨⟨a,hk,p,e⟩,f⟩ := (Nouns.full _ _ _ _ _ _ _).mp hb
    exact ⟨⟨m,p⟩,a,hk,e,f⟩
  · rintro ⟨⟨m,p⟩,a,hk,e,f⟩
    exact ⟨d,m,_,(Nouns.full _ _ _ (c,n) x h w).mpr ⟨⟨a,hk,p,e⟩,f⟩,rfl,rfl⟩

def words (split : Bool) (i : Frame) (s : Seat) (entry : Nouns.Entry) (k : Nat) :=
  (histories split i s entry k).map fun (d,((c,n),_,_),w) => (d,c,n,w)

theorem words_iff (split : Bool) (i : Frame) (s : Seat) (entry : Nouns.Entry) (k : Nat)
    (d : Denoted) (c : Case) (n : Count) (w : String) :
    (d,c,n,w) ∈ words split i s entry k ↔
      License i d s c ∧ Nominal.Numbered k n ∧ (c,n) ∈ Nouns.analyze entry w := by
  rw [words,List.mem_map]
  constructor
  · rintro ⟨⟨_,⟨⟨_,_⟩,x,h⟩,_⟩,b,e⟩
    simp only [Prod.mk.injEq] at e
    rcases e with ⟨rfl,rfl,rfl,rfl⟩
    obtain ⟨p,_,hk,rfl,f⟩ := (histories_iff ..).mp b
    have a := (Nouns.reverse split _ _).mp (((Nouns.inflect split).realizes _ _).mpr ⟨h,f⟩)
    obtain ⟨m,hm,u⟩ := a
    obtain rfl := Construction.number_unique hk hm
    exact ⟨p,hk,u⟩
  · rintro ⟨⟨m,p⟩,hk,u⟩
    have read := (Nouns.read_iff (plan d s) i entry w c n).mpr ⟨u,p⟩
    obtain ⟨x,h,b⟩ := (Nouns.inverse (plan d s) split ⟨i,entry,k⟩ w c n).mpr ⟨hk,read⟩
    obtain ⟨⟨a,_,_,e⟩,f⟩ := (Nouns.full _ _ _ _ _ _ _).mp b
    exact ⟨_,(histories_iff ..).mpr ⟨⟨m,p⟩,a,hk,e,f⟩,rfl⟩

theorem realizes (split : Bool) (i : Frame) (s : Seat) (entry : Nouns.Entry) (k : Nat)
    (d : Denoted) (c : Case) (n : Count) :
    (∃ w, (d,c,n,w) ∈ words split i s entry k) ↔
      (d,c) ∈ choices i s n ∧ entry.Available ∧ Nominal.Numbered k n := by
  rw [choices_iff]
  constructor
  · rintro ⟨w,b⟩
    rw [words,List.mem_map] at b
    obtain ⟨⟨_,⟨⟨_,_⟩,x,h⟩,_⟩,p,e⟩ := b
    simp only [Prod.mk.injEq] at e
    rcases e with ⟨rfl,rfl,rfl,rfl⟩
    obtain ⟨u,a,hk,_⟩ := (histories_iff ..).mp p
    exact ⟨u,a,hk⟩
  · rintro ⟨⟨m,p⟩,a,hk⟩
    obtain ⟨h,w,t⟩ := Nouns.continues (plan d s) split ⟨i,entry,k⟩ (c,n)
      ⟨entry,c,k⟩ ⟨a,hk,p,rfl⟩
    have r := (Nouns.inverse (plan d s) split ⟨i,entry,k⟩ w c n).mp ⟨_,h,t⟩
    exact ⟨w,(words_iff ..).mpr ⟨⟨m,p⟩,hk,((Nouns.read_iff ..).mp r.2).1⟩⟩

/-! Inversion across *both* participant positions. Present kta can
restore a single genitive. With an intended object, its non-locus
readings necessarily discharge either the agent or the object. -/

def Joint (i : Frame) (d : Denoted) :=
  d = .locus ∧ (∃ t, i.family = .kta t) ∧ i.valency = .objectIntended ∧
    (i.motion = true ∨ i.ingestion = true) ∧
    Unexpressed ⟨slot i .actor,i.prior⟩ ∧ Unexpressed ⟨slot i .patient,i.prior⟩

theorem double_iff (i : Frame) (d : Denoted) (n m : Count) :
    (d,.gen) ∈ choices i .actor n ∧ (d,.gen) ∈ choices i .patient m ↔ Joint i d := by
  rw [genitive_iff,genitive_iff]
  constructor
  · rintro ⟨⟨u,_,a,r⟩,_,p,o,_⟩
    have v : i.valency = .objectIntended := p.resolve_left (by decide)
    have z : Restored i d := r.resolve_right fun f => by
      have eq := f.2.1 ⟨p,o⟩
      contradiction
    obtain ⟨t,k,_⟩ := z
    have na : d ≠ .agent := a.1
    have no : d ≠ .object := o.1
    have g := u.2
    simp [Reading,k,Passive,v,na,no,PlaceKta] at g
    exact ⟨g.1,⟨t,k⟩,v,g.2,a.2,o.2⟩
  · rintro ⟨rfl,⟨t,k⟩,v,f,a,o⟩
    have u : Meaning i .locus := by simp [Meaning,Reading,k,PlaceKta,v,f]
    have r : Restored i .locus := ⟨t,k,.inr rfl⟩
    exact ⟨⟨u,.inl rfl,⟨by decide,a⟩,.inl r⟩,u,.inr v,⟨by decide,o⟩,.inl r⟩

theorem double_words_iff (split : Bool) (i : Frame) (d : Denoted)
    (a o : Nouns.Entry) (j k : Nat) (n m : Count) (x y : String) :
    (d,.gen,n,x) ∈ words split i .actor a j ∧
    (d,.gen,m,y) ∈ words split i .patient o k ↔
      Joint i d ∧ Nominal.Numbered j n ∧ Nominal.Numbered k m ∧
      (.gen,n) ∈ Nouns.analyze a x ∧ (.gen,m) ∈ Nouns.analyze o y := by
  have h := double_iff i d n m
  rw [choices_iff,choices_iff] at h
  rw [words_iff,words_iff,← h]
  exact ⟨fun ⟨⟨p,b,e⟩,q,c,f⟩ => ⟨⟨p,q⟩,b,c,e,f⟩,
    fun ⟨⟨p,q⟩,b,c,e,f⟩ => ⟨⟨p,b,e⟩,q,c,f⟩⟩

/-! Worked controls. The sample words are isolated forms, with the same
head reading shared by the two nouns. -/

def eating : Frame :=
  { family := .kta .past, verb := {key := .other}, stem := "bhukta",
    valency := .objectIntended, event := 7, actor := 2, patient := 3,
    ingestion := true, ending := ['t','a'] }

def singing : Frame :=
  { eating with
    family := .krtya 1, verb := {key := .gai}, stem := "geya",
    ingestion := false, ending := ['y','a'] }

def mark (event : Nat) : Expression := ⟨⟨event,2,.agent⟩,some .compound⟩

theorem eating_controls :
    roles eating = [.object,.locus] ∧
    choices eating .actor .sg = [(.object,.instr),(.locus,.gen)] ∧
    choices eating .patient .sg = [(.object,.nom),(.locus,.gen)] ∧
    choices {eating with prior := [mark 7]} .actor .sg =
      [(.object,.nom),(.locus,.nom)] ∧
    choices {eating with prior := [mark 8]} .actor .sg = choices eating .actor .sg ∧
    choices {eating with valency := .objectUnintended} .patient .sg = [] ∧
    roles {eating with valency := .objectUnintended} = [.action,.locus] ∧
    roles {eating with phase := .beginning} = [.agent,.object,.locus] := by
  decide +kernel

theorem singing_controls :
    choices singing .actor .sg = [(.agent,.nom),(.object,.instr),(.object,.gen)] ∧
    choices singing .patient .sg = [(.agent,.gen),(.object,.nom)] ∧
    roles {singing with verb := {key := .gang}} = [.object] ∧
    roles {singing with verb := {key := .gai,pre := ["pra"]}} = [.object] ∧
    choices {singing with family := .finite .lat} .actor .sg =
      [(.agent,.nom),(.object,.instr)] := by
  decide +kernel

def writer : Frame :=
  { eating with
    family := .ordinary 1 none .aka .other, stem := "lekhaka",
    ingestion := false, ending := ['a','k','a'] }

def gift : Frame :=
  { eating with
    family := .gift .tak, verb := {key := .han}, companion := some "go",
    guest := true, arghaDue := true, ingestion := false, stem := "goghna", ending := ['a'] }

/-- Synthetic changes of the source or marker fields isolate vetoes.
No assertion that such changes preserve attested lexical formation. -/
theorem scope_controls :
    choices writer .patient .sg = [(.agent,.gen)] ∧
    choices {writer with family := .ordinary 1 none .aka .future} .patient .sg =
      [(.agent,.acc)] ∧
    choices {writer with family := .ordinary 1 (some .action) .none .other} .actor .sg =
      [(.action,.instr)] ∧
    choices {writer with family := .ordinary 1 (some .action) .none .other} .patient .sg =
      [(.action,.gen)] ∧
    choices {writer with family := .ordinary 1 none .inAffix .debt} .patient .sg =
      [(.agent,.acc)] ∧
    choices {writer with ending := ['u']} .patient .sg = [(.agent,.acc)] ∧
    choices {writer with family := .khal 1} .actor .sg = [(.object,.instr)] ∧
    choices {writer with family := .kta .present} .actor .sg = [(.object,.gen)] ∧
    choices {writer with family := .kta .past} .actor .sg = [(.object,.instr)] ∧
    roles {writer with family := .kta .past, motion := true} = [.agent,.object,.locus] ∧
    roles gift = [.recipient] ∧
    roles {gift with guest := false} = [] ∧
    roles {writer with family := .unadi 4, stem := "bhīma"} =
      [.agent,.object,.instrument,.source,.locus] ∧
    roles {writer with family := .unadi 4, entries := [⟨44,"lekhaka",5⟩]} =
      [.agent,.object,.instrument,.locus] := by
  decide +kernel

theorem eating_words :
    (.locus,.gen,.sg,"devadattasya") ∈
      words false eating .actor (.ordinary "devadatta" .masc) 1 ∧
    (.locus,.gen,.sg,"odanasya") ∈
      words false eating .patient (.ordinary "odana" .masc) 1 := by
  decide +kernel

end Panini.Whole.KrtRole
