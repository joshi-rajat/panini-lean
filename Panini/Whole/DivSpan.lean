import Panini.Whole.StackForced
import Panini.Whole.StakeContest

/-!
# Inferring which preverbs enter the case contest for div

The frame is no longer given a list of preverbs. Each word surrounding
the same occurrence of div is analyzed in context. The register determines
whether verbal particles may also follow the root or stand apart. The
noun is read in isolation. Only placement constraints, not Vedic accents
or all constraints on preverb combination, are modeled here.
-/

namespace Panini.Whole.Cases.Test
open Batch
open B063 (Case Count)
variable {I : Type}

def within (d : Test I) (pass : I → Bool) (p : I → Prop)
    (agree : ∀ x, pass x = true ↔ p x) : Test I where
  accept q := pass q.input && d.accept q
  allows q := p q.input ∧ d.allows q
  agrees q := by simp [agree,d.agrees]

end Panini.Whole.Cases.Test

namespace Panini.Whole.DivSpan
open Batch Stack Cases Certified Genitives
open B063 (Case Count)

structure Scene where
  event : Nat
  before : List Token
  after : List Token
  text : Genitives.Register
  sense : Sense
  argument : CaseAssignment.Argument
  relational : Bool := false

def verb (x : Scene) : Certified.Particles.Action :=
  ⟨x.event,.other "div",false⟩

def register (x : Scene) : B017.Register :=
  match x.text with
  | .ordinary => .ordinary
  | .mantra | .brahmana => .vedic

def frame (x : Scene) : Genitives.Frame :=
  {root := .div, sense := x.sense, argument := x.argument,
   relational := x.relational, text := x.text,
   preverbs := ((x.before ++ x.after).filter (bit (verb x) true)).map Token.word}

def attached (x : Scene) :=
  decide (x.argument.target.predicate = x.event) &&
  decide (0 < Stack.count (register x) (verb x) true x.before.reverse) &&
  decide (0 < Stack.count (register x) (verb x) false x.after)

def Aligned (x : Scene) :=
  x.argument.target.predicate = x.event ∧
    Spans (register x) true (x.before.reverse.map (bit (verb x) true)) ∧
    Spans (register x) false (x.after.map (bit (verb x) true))

theorem not_kr (x : Scene) : (verb x).root ≠ .krn := by simp [verb]

theorem placement (x : Scene) : attached x = true ↔ Aligned x := by
  simp only [attached,Bool.and_eq_true,decide_eq_true_eq,Aligned,and_assoc,
    layout _ _ _ _ (not_kr x)]

def Prefixed (x : Scene) :=
  ∃ t ∈ x.before ++ x.after, Stack.Prefix (verb x) true t

theorem prefix_iff (x : Scene) : (frame x).preverbs ≠ [] ↔ Prefixed x := by
  rw [← List.isEmpty_eq_false_iff,Particles.any_mem]
  simp only [frame,Prefixed,List.mem_map,List.mem_filter,bit_iff _ _ _ (not_kr x)]
  exact ⟨fun ⟨_,t,k,_⟩ => ⟨t,k⟩,fun ⟨t,k⟩ => ⟨_,t,k,rfl⟩⟩

def setup (p : Test Genitives.Frame) :=
  (p.along frame).within attached Aligned placement

theorem setup_iff (p : Test Genitives.Frame) (x : Scene) (n : Count) (c : Case) :
    (setup p).plan.permits x n c ↔ Aligned x ∧ p.plan.permits (frame x) n c := Iff.rfl

def test := setup Stake.reference
def ranked (w : Stake.Scores) := setup (Stake.contest.ranked w)

def Direct (x : Scene) :=
  CaseAssignment.Unexpressed x.argument ∧ x.argument.target.role = .object

def Deal (x : Scene) :=
  x.relational = false ∧ (x.sense = .wagering ∨ x.sense = .trade)

def Allowed (x : Scene) (c : Case) :=
  Aligned x ∧ Direct x ∧
    ((c = .gen ∧ Deal x ∧ (Prefixed x ∨ x.text ≠ .brahmana)) ∨
     (c = .acc ∧ (¬ Deal x ∨ Prefixed x ∨ x.text = .brahmana)))

theorem special (x : Scene) : DivObject (frame x) ↔ Direct x ∧ Deal x := by
  simp [DivObject,Direct,Deal,frame,and_assoc]

theorem permits (x : Scene) (n : Count) (c : Case) :
    test.plan.permits x n c ↔ Allowed x c := by
  rw [test,setup_iff,Stake.intends,Stake.Intends,Stake.Choice,Stake.Keeps,Stake.Opens,
    special,prefix_iff]
  change (_ ∧ ((Direct x ∧ Deal x) ∧
    (c = .gen ∧ (Prefixed x ∨ x.text ≠ .brahmana) ∨ c = .acc ∧ (Prefixed x ∨ x.text = .brahmana)) ∨
    ¬(Direct x ∧ Deal x) ∧ Direct x ∧ c = .acc)) ↔ _
  by_cases h : Direct x <;> by_cases g : Deal x <;> simp [Allowed,h,g]

-- connects: Panini.Whole.StackForced | Panini.Whole.StakeContest | scored | With preverbs inferred from positioned tokens the same comparison of scores implements the case choices.
theorem scored {w : Stake.Scores} (h : Stake.Faithful w) (x : Scene) (n : Count) (c : Case) :
    (ranked w).plan.permits x n c ↔ Allowed x c := by
  rw [ranked,setup_iff,Stake.faithful h,← permits x n c,test,setup_iff]

end Panini.Whole.DivSpan
