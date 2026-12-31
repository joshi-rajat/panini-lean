import Panini.Whole.CompoundText
import Panini.Whole.Arguments
import Panini.Whole.EndToEnd

/-!
# External case of a complete ordinary compound

The outer argument uses the referent of the final head. A further
residual genitive instead uses that head's word occurrence and an
external governor not among this compound's words. These are two
exclusive intended constructions. Alternatives from other specific
case rules are outside this ordinary domain.
-/

namespace Panini.Whole.CompoundText
open Batch Certified Nested
open CaseAssignment (Role Expression Argument Unexpressed)
open B063 (Count Case)

inductive Use where
  | argument (event : Nat) (role : Role) (marks : List Expression)
  | relative (governor : Nat)
  deriving DecidableEq, Repr

inductive Frame where
  | role (slot : Argument)
  | relative (d h : Nat) (span : List Nat) (links : Residual.Edges)

def frame (u : Context) (t : Tree) : Use → Frame
  | .argument k r es => .role ⟨⟨k,t.head.referent,r⟩,es⟩
  | .relative h => .relative t.head.id h (t.tokens.map Token.id) u.links

def accept (q : CaseAssignment.Query Frame) :=
  match q.input with
  | .role x => Arguments.ordinary ⟨x,q.number,q.row,q.affix⟩
  | .relative d h ids links =>
    !(ids.contains h) && CaseOptions.residue ⟨Residual.focus links d h,q.number,q.row,q.affix⟩

def Admits : Frame → Prop
  | .role _ => True
  | .relative d h ids links => h ∉ ids ∧ Residual.Connects links d h

def row : Frame → Case
  | .role x => if CaseAssignment.pending x then Arguments.row x.target.role else .nom
  | .relative .. => .gen

def Law (q : CaseAssignment.Query Frame) :=
  Admits q.input ∧ CaseAssignment.Reads q (row q.input)

theorem compatible (q : CaseAssignment.Query Frame) : accept q = true ↔ Law q := by
  rcases q with ⟨f,n,c,a⟩
  cases f with
  | role x =>
    simp only [accept,Arguments.ordinary_exact,Arguments.Prescribed,Law,Admits,true_and,row]
    by_cases h : Unexpressed x
    · simp [CaseAssignment.exactScope.iff_spec,h,CaseAssignment.Reads]
    · simp [CaseAssignment.exactScope.iff_spec,h,CaseAssignment.Reads]
  | relative d h ids links =>
    simp [accept,CaseOptions.exactResidue.iff_spec,CaseOptions.residueSpec,Law,Admits,
      CaseAssignment.Reads,CaseAssignment.Related,Residual.focus,Residual.Connects,row,and_assoc]

def test : Cases.Test Frame := ⟨accept,Law,compatible⟩

theorem permits (f : Frame) (n : Count) (c : Case) :
    test.plan.permits f n c ↔ Admits f ∧ c = row f := by
  change Law (Cases.canonical f n c) ↔ _
  rw [Law,Cases.reads_iff]
  rfl

theorem argument_row (u : Context) (t : Tree) (k : Nat) (r : Role) (es : List Expression)
    (c : Case) :
    c = row (frame u t (.argument k r es)) ↔
      let x : Argument := ⟨⟨k,t.head.referent,r⟩,es⟩
      (Unexpressed x ∧ c = Arguments.row r) ∨ (¬Unexpressed x ∧ c = .nom) := by
  by_cases h : Unexpressed ⟨⟨k,t.head.referent,r⟩,es⟩ <;>
    simp [frame,row,CaseAssignment.exactScope.iff_spec,h]

theorem frame_eq {a b : Tree} (e : a.tokens = b.tokens) (u : Context) (p : Use) :
    frame u a p = frame u b p := by
  have k := congrArg List.getLast? e
  rw [last a,last b] at k
  have h : a.head = b.head := by simpa [List.getLast?_append] using k
  cases p <;> simp [frame,h,e]

end Panini.Whole.CompoundText
