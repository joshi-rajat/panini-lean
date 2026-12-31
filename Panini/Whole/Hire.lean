import Panini.Whole.RoleContrast

/-!
# Ranking means, hiring and the dual

In this family the positive maximum of the supplied efficacy ordering
determines eligibility, including ties. Hiring for a specified positive
term can instead name the same participant as recipient. A joint name
under div is checked separately and never confused with this alternative.
-/

namespace Panini.Whole.Hire
open Batch Designation Certified.Relations Contrast
open Certified.CaseAssignment (Role)
open B063 (Case Count)

structure Scene where
  token : Nat
  action : B015.Scene
  focus : Nat
  rank : Scale
  exchange : ExchangeType

def target (a : Scene) (names : List B015.Role) : Target := ⟨a.action,a.focus,names⟩

def Best (a : Scene) :=
  a.focus ∈ a.action.participants ∧ 0 < a.rank a.focus ∧
    ∀ y ∈ a.action.participants, a.rank y ≤ a.rank a.focus

def Contract (a : Scene) :=
  ∃ k, 0 < k ∧ a.exchange = .forConsideration (.fixed k)

def means (a : Scene) := instrument (target a [.karana],a.rank)
def terms (a : Scene) (r : B015.Role) := hire ⟨target a [r],a.exchange,a.rank⟩

-- coverage: 1.4.42 | means_iff | The offered instrument attains a positive maximum. A tie is sufficient.
theorem means_iff (a : Scene) : means a = true ↔ Best a := by
  simp [means,exactInstrument.iff_spec,instrumentSpec,Maximal,target,Best,Nat.pos_iff_ne_zero]

theorem terms_iff (a : Scene) (r : B015.Role) :
    terms a r = true ↔ Contract a ∧ Best a ∧ (r = .sampradana ∨ r = .karana) := by
  simp [terms,exactHire.iff_spec,hireSpec,Maximal,target,Best,Contract,Nat.pos_iff_ne_zero]

def Allows (a : Scene) (r : Role) :=
  Best a ∧ (r = .instrument ∨ (Contract a ∧ r = .recipient))

/-- Restrict this choice to the ordinary means and the identified
contractual extension. The ranking is shared. -/
def plan : Designator Scene where
  event := Scene.token
  participant := Scene.focus
  proposes a r := (means a && r == .instrument) || (terms a .sampradana && r == .recipient)
  grants := Allows
  correct a r := by
    cases r <;> simp [Allows,means_iff,terms_iff,and_comm]

theorem contract_cases (s : Bool) (x : Input Scene) (w : String) (r : Role)
    (n : Count) (hn : Nominal.Numbered x.count n) (hm : x.marks = []) :
    Gives plan s x r w ↔ Allows x.facts r ∧
      (x.entry,Arguments.row r,n) ∈ Unknown.identify w := by
  rw [gives _ _ _ _ _ hn,bare _ _ _ hm]
  rfl

-- coverage: 1.4.44 | hidden_iff | For an unexpressed role, the instrument and recipient histories for a qualifying fixed-term exchange yield a common word exactly in the dual.
-- connects: Panini.Certified.Relations | Panini.Whole.RoleContrast | hidden_iff | Combine the positive ranking and fixed-term checks with the full surface comparison on any available entry.
theorem hidden_iff (s t : Bool) (x : Input Scene) (n : Count)
    (he : x.entry.Available) (hn : Nominal.Numbered x.count n) (hm : x.marks = []) :
    Shares plan s t x .instrument .recipient ↔ Best x.facts ∧ Contract x.facts ∧ n = .du := by
  rw [shares_iff _ _ _ _ _ _ _ he hn,bare _ _ _ hm,bare _ _ _ hm]
  cases n <;> simp [plan,Allows,key,Arguments.row,and_assoc]

def dice (a : Scene) (l : Lexeme) (ns : List B015.Role) :=
  divRun ({target := target a ns,root := l},a.rank)

-- coverage: 1.4.43 | simultaneous | For div test the joint bundle as a single proposal, distinct from two individually licensed names.
theorem simultaneous (a : Scene) (l : Lexeme) (ns : List B015.Role) :
    dice a l ns = true ↔ l = .div ∧ Best a ∧ ns = [.karana,.karman] := by
  simp [dice,exactDiv.iff_spec,divSpec,Best,Maximal,target,Nat.pos_iff_ne_zero]

def exampleInput (k m : Nat) : Input Scene :=
  ⟨⟨0,⟨[1,2],[],[],[]⟩,2,fun _ => 1,.forConsideration (.fixed m)⟩,[],
    .ordinary "rāma" .masc,k⟩

theorem controls :
    let words := (derive plan false).outputs
    words (exampleInput 1 1) = ["rāmeṇa","rāmāya"] ∧
    words (exampleInput 2 1) = ["rāmābhyām","rāmābhyām"] ∧
    words (exampleInput 3 1) = ["rāmaiḥ","rāmebhyaḥ"] ∧
    words (exampleInput 2 0) = ["rāmābhyām"] := by decide +kernel

end Panini.Whole.Hire
