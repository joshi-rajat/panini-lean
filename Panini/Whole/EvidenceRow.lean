import Panini.Whole.Citation
import Panini.Whole.Cases

/-!
# Checking the transmitted row against its own context

A dative meaning with an unexpressed recipient, or an instrument
of yaj in the specified use, licenses comparison with the genitive.
A cited form must belong to the same event reading, key and frame.
We supply the case tests with the ordinary paradigms at exactly
one common number. No slot receives text from a separate example.
-/

namespace Panini.Whole.Citation
open Batch Certified
open CaseAssignment (Argument Unexpressed pending assign)
open UsageConditions (Record Cited Meaning)
open B063 (Count)

structure Context where
  argument : Argument
  verb : String
  vedic : Bool
  record : Record

def meaning (a : Argument) : Meaning :=
  match a.target.role with
  | .recipient => .dative
  | .instrument => .means
  | _ => .other

def row : Slot → UsageConditions.Row
  | .means => .third
  | .recipient => .fourth
  | .genitive => .sixth

def raw (l : Lexeme) (b : String) (n : Count) (t : Slot) := (proposal l b n t).raw

def request (i : Context) (l : Lexeme) (b : String) (n : Count) (t : Slot) :
    UsageConditions.Nominal :=
  ⟨i.vedic,!pending i.argument,meaning i.argument,i.verb,
   raw l b n .means,raw l b n .recipient,raw l b n .genitive,i.record,row t⟩

def permit (i : Context) (l : Lexeme) (b : String) (n : Count) (t : Slot) :=
  let q := request i l b n t
  (assign [.recipient] .dat (Cases.canonical i.argument n .dat) &&
    UsageConditions.recipient q) ||
  (assign [.agent,.instrument] .instr (Cases.canonical i.argument n .instr) &&
    UsageConditions.offering q)

def Suitable (i : Context) (t : Slot) :=
  i.vedic = true ∧ Unexpressed i.argument ∧
    ((i.argument.target.role = .recipient ∧ (t = .recipient ∨ t = .genitive)) ∨
     (i.argument.target.role = .instrument ∧ i.verb = "yaj-devapūjā" ∧
       (t = .means ∨ t = .genitive)))

def Allowed (i : Context) (l : Lexeme) (b : String) (n : Count) (t : Slot) :=
  Suitable i t ∧ Cited i.record (raw l b n t)

theorem applies (a : Argument) (n : Count) :
    (assign [.recipient] .dat (Cases.canonical a n .dat) = true ↔
      Unexpressed a ∧ a.target.role = .recipient) ∧
    (assign [.agent,.instrument] .instr (Cases.canonical a n .instr) = true ↔
      Unexpressed a ∧ (a.target.role = .agent ∨ a.target.role = .instrument)) := by
  simp only [CaseAssignment.exactRecipient.iff_spec,CaseAssignment.exactMeans.iff_spec,
    CaseAssignment.recipientSpec,CaseAssignment.meansSpec,Cases.reads_iff,and_true]
  exact ⟨Iff.rfl,Iff.rfl⟩

-- coverage: 2.3.62 | permission | Only the same recipient and matched evidence license a dative or genitive realization.
-- coverage: 2.3.63 | permission | Only an instrumental participant in the designated yaj construction receives the cited third or sixth row.
-- connects: Panini.Certified.UsageConditions | Panini.Certified.CaseAssignment | permission | Validate the role and expression at one occurrence before checking a complete transmitted text in its keyed frame.
theorem permission (i : Context) (l : Lexeme) (b : String) (n : Count) (t : Slot) :
    permit i l b n t = true ↔ Allowed i l b n t := by
  simp only [permit,Bool.or_eq_true,Bool.and_eq_true,(applies ..).1,(applies ..).2,
    UsageConditions.exactRecipient.iff_spec,UsageConditions.exactOffering.iff_spec,
    UsageConditions.RecipientSpec,UsageConditions.OfferingSpec,request,
    Bool.not_eq_false',CaseAssignment.exactScope.iff_spec,Allowed,Suitable]
  cases e : i.argument.target.role <;> cases t <;>
    simp [meaning,e,row,and_assoc,and_comm,and_left_comm]

end Panini.Whole.Citation
