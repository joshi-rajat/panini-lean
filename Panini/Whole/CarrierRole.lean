import Panini.Whole.GomatiWord
import Panini.Whole.Prakrtya
import Panini.Whole.Arguments

/-!
# A feminine participant, a prior action, and a finite action

One feminine participant is identified by a possessive description.
She is the agent of the completed act and of vrajati. No further case
government, competing predicate, or external sound changes. The output
uses spaces, no pitch marks. These are constructed grammatical tests.
The lexical and semantic restrictions of Gomati and Prakrtya apply.

Test the actual prior expression by the finite ending against the
same event and individual. Do not infer nominative from word order.
-/

namespace Panini.Whole.Carrier
open Batch Certified
open CaseAssignment (Argument Unexpressed)
open B063 (Case Count)

structure Input where
  owner : Gomati.Claim
  first : GatiLyap.Input
  last : Bhuj.Main
  motionId : Nat
  vedic : Bool

def mark (x : Input) : Argument :=
  ⟨⟨x.motionId,x.owner.bearer,.agent⟩,
    [⟨⟨x.motionId,x.last.party.id,.agent⟩,some .ting⟩]⟩

theorem free (x : Input) : Unexpressed (mark x) ↔ x.owner.bearer ≠ x.last.party.id := by
  simp [Unexpressed,mark,eq_comm]

def selects (x : Input) (c : Case) (n : Count) :=
  Arguments.ordinary (Cases.canonical (mark x) n c) &&
  Nominal.acceptsNumber c x.last.party.count n

theorem chosen (x : Input) (c : Case) (n : Count) :
    selects x c n = true ↔
      ((x.owner.bearer ≠ x.last.party.id ∧ c = .instr) ∨
        (x.owner.bearer = x.last.party.id ∧ c = .nom)) ∧
      Nominal.Numbered x.last.party.count n := by
  simp only [selects,Bool.and_eq_true,Arguments.ordinary_exact,Nominal.number_iff,
    Arguments.Prescribed,Cases.reads_iff]
  change ((Unexpressed (mark x) ∧ c = .instr) ∨ (¬Unexpressed (mark x) ∧ c = .nom)) ∧ _ ↔ _
  simp [free]

theorem agreement (x : Input) (h : Bhuj.Going x.last) :
    x.last.party.count = 1 :=
  (Agreement.count_iff _ .parasmai .prathama .eka).mp h.2.2.2.2.2

theorem subject (x : Input) (h : Bhuj.Going x.last) :
    selects x .nom .sg = true ↔ x.owner.bearer = x.last.party.id := by
  simp [chosen,Nominal.Numbered,agreement x h]

/-- A label for the current finite occurrence cannot also name one
of the two tokens in the earlier compound. -/
def Distinct (x : Input) :=
  x.motionId ≠ x.first.first ∧ x.motionId ≠ x.first.head

def Eligible (x : Input) :=
  Gomati.Holds x.owner ∧ Distinct x ∧ x.owner.bearer = x.last.party.id ∧
    Prakrtya.Ready x.first x.last

theorem same (x : Input) (h : Eligible x) :
    x.first.agent = x.owner.bearer ∧ x.first.phase < x.last.whenHere.start ∧
    x.last.party.count = 1 := by
  obtain ⟨_,_,a,_,_,b,t,d,f⟩ := h
  have e := d.2.2.1
  exact ⟨e.1.trans (b.trans a.symm),t ▸ e.2,agreement x f⟩

def permitted (x : Input) := decide (x.motionId ≠ x.first.first ∧ x.motionId ≠ x.first.head)
  && selects x .nom .sg

theorem permits (x : Input) (h : Prakrtya.Ready x.first x.last) :
    permitted x = true ↔ Distinct x ∧ x.owner.bearer = x.last.party.id := by
  rw [permitted,Bool.and_eq_true,decide_eq_true_eq,subject x h.2.2.2.2.2]
  rfl

end Panini.Whole.Carrier
