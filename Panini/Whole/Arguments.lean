import Panini.Whole.Cases

/-!
# A single ordinary argument and its prior expressions

The caller supplies a technical role. The only potentially non-intrinsic
content remaining on the noun is this role. In particular there is no
second construction calling for a special case. If the role is already
conveyed we compute the first case on the remaining intrinsic content.
-/

namespace Panini.Whole.Arguments
open Batch Grammar Cases Certified.CaseAssignment
open B063 (Count Case)
open Certified.CaseOptions (plain exactPlain plainSpec)
open Construction

def intrinsic : List Certified.CaseOptions.Content := [.stem,.gender,.number]

def row : Role → Case
  | .object => .acc
  | .recipient => .dat
  | .instrument | .agent => .instr
  | .source => .abl
  | .locus => .loc

def ordinary (q : Query Argument) :=
  if pending q.input then
    assign [.object] .acc q || assign [.recipient] .dat q ||
    assign [.agent,.instrument] .instr q || assign [.source] .abl q ||
    locative ⟨⟨.other,.argument q.input⟩,q.number,q.row,q.affix⟩
  else plain ⟨intrinsic,q.number,q.row,q.affix⟩

def Prescribed (q : Query Argument) :=
  (Unexpressed q.input ∧ Reads q (row q.input.target.role)) ∨
    (¬Unexpressed q.input ∧ Reads q .nom)

-- coverage: 2.3.1 | ordinary_exact | Test prior expression at exactly the supplied occurrence before choosing between a role and the remaining intrinsic nominal content.
-- coverage: 2.3.46 | ordinary_exact | Once the sole relation is expressed, the remaining intrinsic content triggers the first row.
-- connects: Panini.Certified.CaseAssignment | Panini.Certified.CaseOptions | ordinary_exact | Route a single argument through the expression test, five case prescriptions and the first-case rule.
theorem ordinary_exact (q : Query Argument) : ordinary q = true ↔ Prescribed q := by
  unfold ordinary
  split
  · rename_i h
    have free := exactScope.iff_spec _ |>.mp h
    simp only [Bool.or_eq_true,exactObject.iff_spec,exactRecipient.iff_spec,
      exactMeans.iff_spec,exactSource.iff_spec,exactLocative.iff_spec]
    cases hr : q.input.target.role <;>
      simp [Prescribed,objectSpec,recipientSpec,meansSpec,sourceSpec,locativeSpec,
        Distance,Locus,free,hr,row,Reads]
  · rename_i h
    have used := mt (exactScope.iff_spec _).mpr h
    simp [Prescribed,used,exactPlain.iff_spec,plainSpec,intrinsic,Reads]

def simple : Test Argument := ⟨ordinary,Prescribed,ordinary_exact⟩

-- connects: Panini.Whole.Construction | Panini.Certified.CaseAssignment | ordinary_word | From an arbitrary role and history of prior expressions to exactly the corresponding case, count and complete isolated word.
theorem ordinary_word (split : Bool) (i : Input Argument) (c : Case) (n : Count) (w : String) :
    (∃ x h, (((c,n),x,h),w) ∈ (simple.plan.derive split).run i) ↔
      Nominal.Numbered i.count n ∧
      ((Unexpressed i.context ∧ c = row i.context.target.role) ∨
        (¬ Unexpressed i.context ∧ c = .nom)) ∧
      (c,n) ∈ Paradigm.analyze i.stem i.gender w := by
  rw [Test.full]
  simp only [simple,Prescribed,reads_iff]
  rfl

def role : B024.Role → Role
  | .karman => .object
  | .kartr => .agent
  | .karana => .instrument
  | .sampradana => .recipient

def slot (s : B024.Slot) : Slot := ⟨s.event,s.participant,role s.role⟩
def channel (m : B024.Mark) : Expression := ⟨slot m.slot,some m.via⟩
def argument (ms : List B024.Mark) (s : B024.Slot) : Argument := ⟨slot s,ms.map channel⟩

theorem slot_eq (s t : B024.Slot) : slot s = slot t ↔ s = t := by
  rcases s with ⟨_,_,r⟩
  rcases t with ⟨_,_,p⟩
  cases r <;> cases p <;> simp [slot,role]

theorem free_iff (ms : List B024.Mark) (s : B024.Slot) :
    Unexpressed (argument ms s) ↔ B024.expressed ms s = false := by
  rw [← Bool.not_eq_true, B024.expressed_iff]
  simp only [Unexpressed,argument,List.forall_mem_map,channel,slot_eq]
  constructor
  · rintro free ⟨m,hm,eq,hn⟩
    have f := free m hm eq
    cases e : m.via <;> simp_all
  · intro h m hm eq
    have he : m.via = .sup := by
      apply Decidable.byContradiction
      intro ne
      exact h ⟨m,hm,eq,ne⟩
    simp [he]

theorem ordinary_case (ms : List B024.Mark) (s : B024.Slot) (n : Count) (c : Case) :
    simple.plan.permits (argument ms s) n c ↔
      c ∈ Roles.rows ms s .plain (Roles.nominalCount n) := by
  change Prescribed (canonical _ _ _) ↔ _
  unfold Prescribed
  rw [reads_iff,reads_iff]
  change (Unexpressed (argument ms s) ∧ c = row (role s.role) ∨
      ¬Unexpressed (argument ms s) ∧ c = .nom) ↔ _
  rw [free_iff]
  rcases s with ⟨e,x,r⟩
  cases he : B024.expressed ms ⟨e,x,r⟩ <;> cases r <;>
    simp [Roles.rows,he,B024.assign,B024.roleCases,B024.objectCases,B024.optionalDative,
      B026.nominal,B026.links,B026.inflect,Roles.nominalRow,Roles.localRow,row,role]

end Panini.Whole.Arguments
