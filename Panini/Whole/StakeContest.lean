import Panini.Whole.CaseContest
import Panini.Whole.StakeWord

/-!
# Which scores implement the div prescription?

Use only four rule tests. The default object case is a candidate,
along with the three transactional prescriptions. Outside the latter
the default stands alone when its own antecedents hold. Other
constructions do not compete here. Higher numbers win and tied rules
pool their permitted cases.
-/

namespace Panini.Whole.Stake
open Batch Cases Certified Genitives
open B063 (Count Case)

inductive Rule where
  | object | genitive | preverb | register
  deriving DecidableEq, Repr

def base := (localRule CaseAssignment.exactObject).along Frame.argument

def Object (f : Frame) :=
  CaseAssignment.Unexpressed f.argument ∧ f.argument.target.role = .object

theorem base_iff (f : Frame) (n : Count) (c : Case) :
    base.allows (canonical f n c) ↔ Object f ∧ c = .acc := by
  change CaseAssignment.objectSpec (canonical f.argument n c) ↔ _
  simp only [CaseAssignment.objectSpec,reads_iff,Object,and_assoc]
  rfl

def reference := test.overrides base

def Intends (f : Frame) (c : Case) :=
  Choice f c ∨ (¬DivObject f ∧ Object f ∧ c = .acc)

theorem intends (f : Frame) (n : Count) (c : Case) :
    reference.plan.permits f n c ↔ Intends f c := by
  change (test.overrides base).allows (canonical f n c) ↔ _
  rw [Test.priority,choice,base_iff,← not_exists,possible]
  rfl

def rule : Rule → Test Frame
  | .object => base
  | .genitive => ordinary
  | .preverb => optional
  | .register => required

def contest : Contest Frame Rule := ⟨[.object,.genitive,.preverb,.register],rule⟩

abbrev Scores := Rule → Nat

def Faithful (w : Scores) :=
  w .object < w .genitive ∧ w .genitive ≤ w .preverb ∧ w .genitive < w .register

def Competing (f : Frame) : Rule → Prop
  | .object => Object f
  | .genitive => DivObject f
  | .preverb => DivObject f ∧ f.preverbs ≠ []
  | .register => DivObject f ∧ f.preverbs = [] ∧ f.text = .brahmana

def Offers (c : Case) : Rule → Prop
  | .object | .register => c = .acc
  | .genitive => c = .gen
  | .preverb => c = .gen ∨ c = .acc

theorem proposal (f : Frame) (n : Count) (c : Case) (r : Rule) :
    (contest.propose r).plan.permits f n c ↔ Competing f r ∧ Offers c r := by
  change (rule r).allows (canonical f n c) ↔ _
  cases r <;> simp only [rule,base_iff,plain,option,instead,Competing,Offers,and_assoc]

theorem active (f : Frame) (n : Count) (r : Rule) :
    contest.Active f n r ↔ Competing f r := by
  change (∃ c, (contest.propose r).plan.permits f n c) ↔ _
  simp only [proposal]
  constructor
  · exact fun ⟨_,h,_⟩ => h
  · intro h
    cases r
    · exact ⟨.acc,h,rfl⟩
    · exact ⟨.gen,h,rfl⟩
    · exact ⟨.gen,h,.inl rfl⟩
    · exact ⟨.acc,h,rfl⟩

def Top (w : Scores) (f : Frame) (r : Rule) :=
  (Object f → w .object ≤ w r) ∧
  (DivObject f → w .genitive ≤ w r) ∧
  (DivObject f ∧ f.preverbs ≠ [] → w .preverb ≤ w r) ∧
  (DivObject f ∧ f.preverbs = [] ∧ f.text = .brahmana → w .register ≤ w r)

theorem highest (w : Scores) (f : Frame) (n : Count) (r : Rule) :
    contest.Top w f n r ↔ Top w f r := by
  simp only [Contest.Top,active]
  simp [contest,Competing,Top]

def Won (w : Scores) (f : Frame) (c : Case) (r : Rule) :=
  Competing f r ∧ Offers c r ∧ Top w f r

def Result (w : Scores) (f : Frame) (c : Case) :=
  Won w f c .object ∨ Won w f c .genitive ∨ Won w f c .preverb ∨ Won w f c .register

theorem result (w : Scores) (f : Frame) (n : Count) (c : Case) :
    (contest.ranked w).plan.permits f n c ↔ Result w f c := by
  simp only [Contest.selected,proposal,highest,and_assoc]
  simp [Result,Won,contest]


theorem permitted {w : Scores} {f : Frame} {c : Case} (m : Result w f c) :
    c = .gen ∨ c = .acc := by
  rcases m with x|x|x|x
  · exact .inr x.2.1
  · exact .inl x.2.1
  · exact x.2.1
  · exact .inr x.2.1

theorem branches {w : Scores} (k : Faithful w) (f : Frame) (c : Case) :
    Result w f c ↔ Intends f c := by
  by_cases d : DivObject f
  · have o : Object f := ⟨d.1,d.2.1⟩
    obtain ⟨k1,k2,k3⟩ := k
    by_cases h : f.preverbs = []
    · by_cases r : f.text = .brahmana <;>
        simp [Result,Won,Competing,Offers,Top,Intends,Choice,Keeps,Opens,d,o,h,r,
          (Nat.le_of_lt k1),(Nat.le_of_lt k3),Nat.le_trans (Nat.le_of_lt k1) (Nat.le_of_lt k3),Nat.not_le.mpr k1,Nat.not_le.mpr k3]
    · simp [Result,Won,Competing,Offers,Top,Intends,Choice,Keeps,Opens,d,o,h,
        (Nat.le_of_lt k1),k2,Nat.le_trans (Nat.le_of_lt k1) k2,Nat.not_le.mpr k1]
      exact fun a _ => Or.inl a
  · simp [Result,Won,Competing,Offers,Top,Intends,Choice,d]

-- connects: Panini.Whole.CaseContest | Panini.Whole.Stake | faithful | The four scored prescriptions agree with the ordered exception model at every case and number under the specified three inequalities.
theorem faithful {w : Scores} (h : Faithful w) (f : Frame) (n : Count) (c : Case) :
    (contest.ranked w).plan.permits f n c ↔ reference.plan.permits f n c := by
  rw [result,intends,branches h]

end Panini.Whole.Stake
