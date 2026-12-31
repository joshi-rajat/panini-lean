import Panini.Whole.Agreement
import Panini.Certified.Mood

/-!
# The addressed singular branch of a directive

Select the loṭ alternative of 3.3.162 with ordinary person agreement
and the active series supplied. Other mood choices, including liṅ,
remain outside this branch. Include the metrical option on pit before
checking any later deletion of hi.
-/

namespace Panini.Whole.Directive
open Batch Certified Grammar
open AgreementEndings (Cell Marked markActions test assign markSpec)

structure Speech where
  event : Nat
  force : Mood.Sense
  actor : Personal.Party
  associate : Option B018.Associate
  metrical : Bool

def query (i : Speech) (a : Mood.Affix) : Mood.Query :=
  {proposed := a,sense := i.force,actor := i.actor.id,event := i.event}

def sip := Agreement.make .parasmai .madhyama .eka

def cell (i : Speech) : Cell :=
  ⟨if i.metrical then .lotV else .lot,.para,
   Personal.person62 sip.person,Personal.number62 sip.number⟩

def hi (marked : Bool) : B062.Imperative := ⟨[],[.h,.i],marked⟩

def requests (i : Speech) :=
  Mood.run .direct Mood.directives (Mood.single .lot) (query i .lot) &&
    (Personal.controller i.actor i.associate == some ⟨sip.person,sip.number⟩) &&
    test assign ⟨cell i,sip.citation⟩ &&
    test (markActions .hi) ⟨cell i,hi false⟩

def Addresses (i : Speech) :=
  Mood.Directive (query i .lot) ∧ i.actor.count = 1 ∧
  ∃ a, i.associate = some a ∧ a.stem = .yusmad ∧ a.participant = i.actor.id

theorem personal (i : Speech) :
    Personal.controller i.actor i.associate = some ⟨sip.person,sip.number⟩ ↔
      i.actor.count = 1 ∧
      ∃ a, i.associate = some a ∧ a.stem = .yusmad ∧ a.participant = i.actor.id := by
  rw [Personal.controller_iff]
  change B018.Person.madhyama = B018.agree _ _ ∧ i.actor.count = 1 ↔ _
  cases i.associate with
  | none => simp [B018.agree]
  | some a =>
    cases e : a.stem <;> by_cases h : a.participant = i.actor.id <;>
      simp [B018.agree,e,h]

theorem allot (i : Speech) :
    AgreementEndings.assignment ⟨cell i,sip.citation⟩ ∧
    markSpec .hi ⟨cell i,hi false⟩ := by
  cases e : i.metrical <;> simp [cell,e,AgreementEndings.assignment,
    AgreementEndings.markSpec,AgreementEndings.IsLot,hi,sip,Agreement.make,
    Personal.person62,Personal.number62] <;> rfl

theorem asks (i : Speech) : requests i = true ↔ Addresses i := by
  simp only [requests,Bool.and_eq_true,Mood.exactDirectiveLot.iff_spec,beq_iff_eq,
    AgreementEndings.exactTing.iff_spec,AgreementEndings.exactHi.iff_spec,
    (allot i).1,(allot i).2,and_true,personal,Addresses,Mood.DirectiveLot]
  simp [Mood.Verb,query]

theorem also_ling (i : Speech) (a : Addresses i) :
    Mood.run .direct Mood.directives (Mood.single .ling) (query i .ling) = true :=
  (Mood.exactDirectiveLing.iff_spec _).mpr ⟨.inl rfl,a.1,rfl⟩

theorem certified (i : Speech) (a : Addresses i) :
    Agreement.CertifiedChoice i.actor i.associate .parasmai sip ∧
    AgreementEndings.assignment ⟨cell i,sip.citation⟩ := by
  exact ⟨(Agreement.controls ..).mpr ⟨(personal ..).mpr a.2,rfl⟩,(allot i).1⟩

def actions (i : Speech) := if i.metrical then Marked.metrical else .hi

def forms (i : Speech) :=
  if requests i then markActions (actions i) (cell i) else []

theorem endings (i : Speech) (x : B062.Imperative) :
    x ∈ markActions (actions i) (cell i) ↔
      x = hi false ∨ (i.metrical = true ∧ x = hi true) := by
  rw [← AgreementEndings.test_iff (markActions (actions i)) ⟨cell i,x⟩]
  cases e : i.metrical
  · simp only [actions,e,Bool.false_eq_true,if_false,AgreementEndings.exactHi.iff_spec]
    simp [markSpec,hi,cell,e,AgreementEndings.IsLot,sip,Agreement.make,
      Personal.person62,Personal.number62]
  · simp only [actions,e,if_true,AgreementEndings.exactVedicHi.iff_spec]
    simp [markSpec,hi,cell,e,sip,Agreement.make,Personal.person62,Personal.number62]

theorem choices (i : Speech) (x : B062.Imperative) :
    x ∈ forms i ↔ Addresses i ∧ (x = hi false ∨ (i.metrical = true ∧ x = hi true)) := by
  rw [forms]
  split <;> simp_all [asks,endings]

end Panini.Whole.Directive
