import Panini.Whole.Distinguish

/-!
# Extent and attainment across the noun inventory

On the selected reading, attainment of the result by the measured action
displaces the ordinary accusative. A different action finishing, or the
same action merely stopping, does not suffice.
-/

namespace Panini.Whole.Extent
open Batch Grammar Nouns CaseSets Cases Distinguish Certified.CaseAssignment
open B063 (Case Count)

def test := (localRule exactAttainment).overrides (localRule exactExtent)

def Allowed (a : Span) (c : Case) :=
  CoversAll a ∧ ((Accomplished a ∧ c = .instr) ∨ (¬Accomplished a ∧ c = .acc))

-- coverage: 2.3.5 | compatible | The ordinary extent rule remains available precisely when the qualifying result is absent and the extent is covered throughout.
-- coverage: 2.3.6 | compatible | Looking for any licensed override gives exactly the specialized local settlement even on an incorrectly labeled proposal.
theorem compatible (q : Query Span) : test.accept q = settle q := by
  have any : (∃ c, attainmentSpec (canonical q.input q.number c)) ↔
      CoversAll q.input ∧ Accomplished q.input := by
    simp only [attainmentSpec,reads_iff]
    exact ⟨fun ⟨_,a,b,_⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨.instr,a,b,rfl⟩⟩
  rw [Bool.eq_iff_iff,test.agrees,resolvedExtent]
  simp only [test,Test.overrides,localRule,attainmentSpec,extentSpec]
  constructor
  · rintro (⟨_,a,b,d⟩|⟨none,a,d⟩)
    · exact ⟨a,.inl ⟨b,d⟩⟩
    · exact ⟨a,.inr ⟨fun b => none .instr ⟨a,b,(reads_iff _ _ _ _).mpr rfl⟩,d⟩⟩
  · rintro ⟨a,⟨b,d⟩|⟨b,d⟩⟩
    · exact .inl ⟨any.mpr ⟨a,b⟩,a,b,d⟩
    · exact .inr ⟨fun _ e => b e.2.1,a,d⟩

def policy : Policy Span where
  rule := test
  assigns := Allowed
  correct a n c := by
    rw [← test.agrees,compatible,resolvedExtent]
    simp only [reads_iff,Allowed]
    rfl

theorem admits (s : Bool) (a : Span) (e : Entry) (k : Nat) :
    (grammar test.plan s).run ⟨a,e,k⟩ ≠ [] ↔
    e.Available ∧ 0 < k ∧ CoversAll a := by
  rw [show test = policy.rule from rfl,policy.admits]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨c,x⟩
    exact x.1
  · intro x
    by_cases h : Accomplished a
    · exact ⟨.instr,x,.inl ⟨h,rfl⟩⟩
    · exact ⟨.acc,x,.inr ⟨h,rfl⟩⟩

def result (w : String) : Option Bool :=
  if (labels w).contains .instr then some true
  else if (labels w).contains .acc then some false else none

theorem decoded (s : Bool) (a : Span) (w : String) :
    policy.Spells s a w ↔ CoversAll a ∧
      ((Accomplished a ∧ result w = some true) ∨ (¬Accomplished a ∧ result w = some false)) := by
  rw [policy.spells]
  change (∃ c, possible w c ∧ Allowed a c) ↔ _
  have pos : result w = some true ↔ possible w .instr := by
    simp [result,labels_iff]
  have neg : result w = some false ↔ possible w .acc := by
    by_cases i : possible w .instr
    · simp [result,labels_iff,i,show ¬possible w .acc from fun a => separates a i]
    · simp [result,labels_iff,i]
  rw [pos,neg]
  constructor
  · rintro ⟨c,u,r,⟨b,rfl⟩|⟨b,rfl⟩⟩
    · exact ⟨r,.inl ⟨b,u⟩⟩
    · exact ⟨r,.inr ⟨b,u⟩⟩
  · rintro ⟨r,⟨b,u⟩|⟨b,u⟩⟩
    · exact ⟨.instr,u,r,.inl ⟨b,rfl⟩⟩
    · exact ⟨.acc,u,r,.inr ⟨b,rfl⟩⟩

-- connects: Panini.Certified.CaseAssignment | Panini.Whole.Ambiguity | recover | Within the extent construction the lone spelling determines the result condition even when the underlying nouns and counts are unknown.
theorem recover {s : Bool} {a : Span} {e : Entry} {k : Nat} {w : String}
    (h : w ∈ (grammar test.plan s).outputs ⟨a,e,k⟩) :
    CoversAll a ∧ (result w = some true ↔ Accomplished a) ∧
      (result w = some false ↔ ¬Accomplished a) := by
  obtain ⟨x,⟨b,z⟩|⟨b,z⟩⟩ := (decoded s a w).mp ⟨e,k,h⟩ <;> simp [x,z,b]

def measure (ends results : List Nat) : Span :=
  ⟨.time,[0,1],.action 8,[(.action 8,0),(.action 8,1)],ends,results⟩

def words (a : Span) := (grammar test.plan false).outputs ⟨a,.ordinary "māsa" .masc,1⟩

theorem controls :
    words (measure [8] [8]) = ["māsena"] ∧
    words (measure [8] [9]) = ["māsam"] ∧
    words (measure [] [8]) = ["māsam"] ∧
    words {(measure [8] [8]) with regions := [0,1,2]} = [] := by decide +kernel

end Panini.Whole.Extent
