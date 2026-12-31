import Panini.Whole.Context
import Panini.Whole.Arguments
import Panini.Certified.Genitives
import Panini.Certified.CaseOptions

/-!
# Competing genitives of kṛt dependents

Use the same predicate, argument, earlier exponents and sibling slots
for both kṛt interfaces. The technical head is supplied. Only the
unclassified affix slot can carry the additional aka or in source.
This stage does not check lexical formation of the head.
-/

namespace Panini.Whole.Dependent
open Batch Grammar Certified Cases
open CaseAssignment (Argument Query Unexpressed Role Slot)
open CaseOptions (Governed)
open B063 (Case Count)

inductive Extra where
  | aka | inAffix | none
  deriving DecidableEq

structure Facts where
  g : Governed
  source : Genitives.Domain := .other
  locus : Bool := false
  extra : Extra := .none

def coarse (d : Facts) : Genitives.Krt :=
  let suffix := match d.g.head.affix with
    | .kta => Genitives.Suffix.kta
    | .other => match d.extra with
      | .aka => .aka | .inAffix => .inAffix | .none => .other
    | _ => .other
  ⟨suffix,d.source,d.locus⟩

def base (d : Facts) : Genitives.Dependents :=
  ⟨some (coarse d),d.g.argument,d.g.others⟩

def Eligible (d : Facts) := CaseOptions.Participant d.g

def Competes (d : Facts) :=
  ∃ s ∈ d.g.others, s.role = .object ∧ Unexpressed ⟨s,d.g.argument.marks⟩ ∧
    s.predicate = d.g.argument.target.predicate

def Priority (d : Facts) := Competes d → d.g.argument.target.role = .object

def Restored (d : Facts) :=
  (coarse d).suffix = .kta ∧ (d.source = .present ∨ d.locus = true)

def Blocked (d : Facts) :=
  ((coarse d).suffix = .aka ∧ d.source = .future) ∨
  ((coarse d).suffix = .inAffix ∧ (d.source = .future ∨ d.source = .debt))

def Special (d : Facts) := d.g.head.affix = .krtya

def Survives (d : Facts) :=
  (¬CaseOptions.Prohibited d.g.head ∨ CaseOptions.Varies d.g.head) ∧
  ¬Blocked d ∧ Priority d ∧ (Special d → ¬CaseOptions.Opposed d.g)

def Genitive (d : Facts) := Eligible d ∧ (Restored d ∨ Survives d)

def Fallback (d : Facts) :=
  ¬Genitive d ∨ (Special d ∧ d.g.argument.target.role = .agent) ∨
    (¬Restored d ∧ CaseOptions.Prohibited d.g.head)

def gen (d : Facts) (n : Count) :=
  let q := canonical (base d) n .gen
  let p := canonical d.g n .gen
  Genitives.dependent Genitives.present q || Genitives.dependent Genitives.place q ||
  (Genitives.priority q && CaseOptions.audit (p,.keep) && !Genitives.cancelled q &&
    (d.g.head.affix != .krtya || CaseOptions.agentChoice p))

def fallback (d : Facts) (n : Count) :=
  let q := canonical (base d) n .gen
  !gen d n || CaseOptions.agentChoice (canonical d.g n .instr) ||
    (!(Genitives.dependent Genitives.present q || Genitives.dependent Genitives.place q) &&
      CaseOptions.audit (canonical d.g n .gen,.cancel))

theorem grant (d : Facts) (n : Count) :
    Genitives.krt (canonical (base d) n .gen) = true ↔ Eligible d := by
  rw [Genitives.exactKrt.iff_spec,Genitives.krtSpec,reads_iff,and_iff_left rfl]
  exact and_iff_right ⟨_,rfl⟩

theorem priority (d : Facts) (n : Count) :
    Genitives.priority (canonical (base d) n .gen) = true ↔ Eligible d ∧ Priority d := by
  rw [Genitives.exactPriority.iff_spec]
  exact and_congr ((Genitives.exactKrt.iff_spec _).symm.trans (grant d n)) Iff.rfl

theorem restored (d : Facts) (n : Count) :
    let q := canonical (base d) n .gen
    (Genitives.dependent Genitives.present q || Genitives.dependent Genitives.place q) = true ↔
    Eligible d ∧ Restored d := by
  simp only [Bool.or_eq_true,Genitives.exactPresent.iff_spec,Genitives.exactPlace.iff_spec,
    Genitives.presentSpec,Genitives.placeSpec,Genitives.Given,reads_iff,and_true]
  simp only [canonical,base,Option.some.injEq,exists_eq_left',Eligible,Restored]
  change (_ ∧ CaseOptions.Participant d.g ∨ _ ∧ CaseOptions.Participant d.g) ↔ _
  change (_ ∧ d.source = .present) ∧ _ ∨ (_ ∧ d.locus = true) ∧ _ ↔ _
  rw [← or_and_right,← and_or_left,and_comm]

theorem banned (d : Facts) (n : Count) :
    Genitives.cancelled (canonical (base d) n .gen) = true ↔ Eligible d ∧ Blocked d := by
  simp only [Genitives.exactBan.iff_spec,Genitives.banSpec,Genitives.Given,reads_iff,and_true]
  simp only [canonical,base,Option.some.injEq,exists_eq_left']
  exact and_comm

theorem keep (d : Facts) (n : Count) :
    CaseOptions.audit (canonical d.g n .gen,.keep) = true ↔
      Eligible d ∧ (¬CaseOptions.Prohibited d.g.head ∨ CaseOptions.Varies d.g.head) := by
  simp only [CaseOptions.exactAudit.iff_spec,CaseOptions.auditSpec,reads_iff,and_true]
  rfl

theorem cancel (d : Facts) (n : Count) :
    CaseOptions.audit (canonical d.g n .gen,.cancel) = true ↔
      Eligible d ∧ CaseOptions.Prohibited d.g.head := by
  simp only [CaseOptions.exactAudit.iff_spec,CaseOptions.auditSpec,reads_iff,and_true]
  rfl

theorem choice (d : Facts) (n : Count) :
    CaseOptions.agentChoice (canonical d.g n .gen) = true ↔
      Special d ∧ Eligible d ∧ ¬CaseOptions.Opposed d.g := by
  simp [CaseOptions.exactAgentChoice.iff_spec,CaseOptions.agentSpec]
  rfl

theorem instrumental (d : Facts) (n : Count) :
    CaseOptions.agentChoice (canonical d.g n .instr) = true ↔
      Special d ∧ Eligible d ∧ d.g.argument.target.role = .agent := by
  simp [CaseOptions.exactAgentChoice.iff_spec,CaseOptions.agentSpec]
  rfl

-- connects: Panini.Certified.Genitives | Panini.Certified.CaseOptions | gen_iff | Apply priority and both vetoes to the ordinary proposal while leaving the two independent restorations intact.
theorem gen_iff (d : Facts) (n : Count) : gen d n = true ↔ Genitive d := by
  have r := restored d n
  simp only at r
  simp only [gen,Bool.or_eq_true,Bool.not_eq_true',← Bool.not_eq_true,Bool.and_eq_true,priority,
    keep,banned,bne_iff_ne,choice] at *
  rw [r]
  by_cases a : Eligible d
  · by_cases k : Special d <;>
      simp [Genitive,Survives,a,show d.g.head.affix = .krtya ↔ Special d from Iff.rfl,k,
        and_assoc,and_left_comm,and_comm]
  · simp [a,Genitive]

theorem fallback_iff (d : Facts) (n : Count) : fallback d n = true ↔ Fallback d := by
  have r := restored d n
  simp only at r
  simp only [fallback,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    gen_iff,instrumental,cancel] at *
  rw [r]
  by_cases a : Eligible d
  · simp [Fallback,a,or_assoc]
  · simp [Fallback,Genitive,a]

def rebase {I J : Type} (i : I) (q : Query J) : Query I := ⟨i,q.number,q.row,q.affix⟩

def accept (q : Query Facts) :=
  (gen q.input q.number && q.row == .gen && q.affix == B063.sup .gen q.number) ||
  (fallback q.input q.number && Arguments.ordinary (rebase q.input.g.argument q))

def Allows (q : Query Facts) :=
  (Genitive q.input ∧ CaseAssignment.Reads q .gen) ∨
  (Fallback q.input ∧ Arguments.Prescribed (rebase q.input.g.argument q))

theorem accepts (q : Query Facts) : accept q = true ↔ Allows q := by
  simp only [accept,Allows,Bool.or_eq_true,Bool.and_eq_true,gen_iff,fallback_iff,
    Arguments.ordinary_exact,beq_iff_eq,CaseAssignment.Reads,B063.readSupIff,and_assoc]
  simp [eq_comm]

def test : Test Facts := ⟨accept,Allows,accepts⟩

def Row (d : Facts) (c : Case) :=
  (Genitive d ∧ c = .gen) ∨
    (Fallback d ∧ ((Unexpressed d.g.argument ∧ c = Arguments.row d.g.argument.target.role) ∨
      (¬Unexpressed d.g.argument ∧ c = .nom)))

theorem row_iff (d : Facts) (c : Case) (n : Count) :
    test.plan.permits d n c ↔ Row d c := by
  change Allows (canonical _ _ _) ↔ _
  rw [Allows,reads_iff]
  change _ ∨ Fallback d ∧ Arguments.Prescribed (canonical d.g.argument n c) ↔ _
  simp only [Arguments.Prescribed,reads_iff]
  rfl

theorem form (s : Bool) (i : Nouns.Context Facts) (w : String) (c : Case) (n : Count) :
    (∃ x h, (((c,n),x,h),w) ∈ (Nouns.grammar test.plan s).run i) ↔
      Nominal.Numbered i.count n ∧ (c,n) ∈ Nouns.analyze i.noun w ∧ Row i.facts c := by
  rw [Nouns.inverse,Nouns.read_iff,row_iff]

theorem no_default_genitive (r : Role) : Arguments.row r ≠ .gen := by
  cases r <;> decide

theorem genitive_iff (d : Facts) : Row d .gen ↔ Genitive d := by
  simp [Row,Ne.symm (no_default_genitive _)]

theorem at_least_one (d : Facts) : ∃ c, Row d c := by
  by_cases g : Genitive d
  · exact ⟨.gen,(genitive_iff d).mpr g⟩
  · by_cases a : Unexpressed d.g.argument
    · exact ⟨_,.inr ⟨.inl g,.inl ⟨a,rfl⟩⟩⟩
    · exact ⟨_,.inr ⟨.inl g,.inr ⟨a,rfl⟩⟩⟩

-- connects: Panini.Whole.Context | Panini.Whole.Arguments | total | Whatever the genitive decision, the surviving choices have exactly the usual lexical and count requirements.
theorem total (s : Bool) (i : Nouns.Context Facts) :
    (Nouns.grammar test.plan s).run i ≠ [] ↔ i.noun.Available ∧ 0 < i.count := by
  rw [Nouns.total,Nouns.Valid,Alternating.has_number]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨n,_,h,_⟩
    exact ⟨n,h⟩
  · rintro ⟨n,h⟩
    obtain ⟨c,a⟩ := at_least_one i.facts
    exact ⟨n,c,h,(row_iff _ _ _).mpr a⟩

theorem realizes (s : Bool) (i : Nouns.Context Facts) (c : Case) (n : Count)
    (e : i.noun.Available) (m : Nominal.Numbered i.count n) :
    (∃ x h w, (((c,n),x,h),w) ∈ (Nouns.grammar test.plan s).run i) ↔ Row i.facts c := by
  constructor
  · rintro ⟨x,h,w,k⟩
    exact ((form _ _ _ _ _).mp ⟨x,h,k⟩).2.2
  · intro r
    obtain ⟨h,w,k⟩ := Nouns.continues test.plan s i (c,n) (i.ask c)
      ⟨e,m,(row_iff _ _ _).mpr r,rfl⟩
    exact ⟨_,h,w,k⟩

end Panini.Whole.Dependent
