import Panini.Whole.ScoreForms

/-!
# Three single-word tests for all four scores

A test asks about the presence or absence of one spelling in one
context. Each uses the same lexical entry and positive raw count.
Only the verb analysis is changed. No labels or rule histories
are observed.
-/

namespace Panini.Whole.Stake
open Cases Nouns Certified.Genitives

def sample (ps : List String) (t : Register) : Frame :=
  { root := .div, sense := .trade, argument := ⟨⟨1,2,.object⟩,[]⟩,
    relational := false, preverbs := ps, text := t }

def first := sample [] .ordinary
def second := sample ["prati"] .ordinary
def third := sample [] .brahmana

theorem appropriate (ps : List String) (t : Register) :
    DivObject (sample ps t) ∧ Object (sample ps t) := by
  simp [DivObject,Object,sample,Certified.CaseAssignment.Unexpressed]

theorem one (w : Scores) : Result w first .acc ↔ w .genitive ≤ w .object := by
  simp [Result,Won,Competing,Offers,Top,first,(appropriate ..).1,(appropriate ..).2]
  simp [sample]

theorem two (w : Scores) : Result w second .acc ↔
    w .genitive ≤ w .object ∨ w .genitive ≤ w .preverb := by
  simp [Result,Won,Competing,Offers,Top,second,(appropriate ..).1,(appropriate ..).2]
  simp [sample]
  omega

theorem three (w : Scores) : Result w third .gen ↔
    w .object ≤ w .genitive ∧ w .register ≤ w .genitive := by
  simp [Result,Won,Competing,Offers,Top,third,(appropriate ..).1,(appropriate ..).2]
  simp [sample]

def Passes (p : Test Frame) (s : Bool) (e : Entry) (k : Nat) (x y : String) :=
  ¬Emits p s e k first y ∧ Emits p s e k second y ∧ ¬Emits p s e k third x

theorem three_tests {s : Bool} {e : Entry} {k : Nat} {x y : String}
    (a : Form s e k .gen x) (b : Form s e k .acc y) (w : Scores) :
    Passes (contest.ranked w) s e k x y ↔ Faithful w := by
  rw [Passes,detects (.inr rfl) b,detects (.inr rfl) b,detects (.inl rfl) a,
    one,two,three,Faithful]
  omega


def scores (o g p r : Nat) : Scores
  | .object => o
  | .genitive => g
  | .preverb => p
  | .register => r

theorem standard : Faithful (scores 0 1 1 2) := by
  unfold Faithful
  decide

theorem target {s : Bool} {e : Entry} {k : Nat} {x y : String}
    (a : Form s e k .gen x) (b : Form s e k .acc y) :
    Passes reference s e k x y := by
  have m := (three_tests a b _).mpr standard
  unfold Passes Emits at m ⊢
  rw [equal_plans standard] at m
  exact m

def Correct (w : Scores) :=
  ∀ s e k f u, Emits (contest.ranked w) s e k f u ↔ Emits reference s e k f u

def gold := Entry.ordinary "dhana" .neuter

theorem examples : Form false gold 1 .gen "dhanasya" ∧ Form false gold 1 .acc "dhanam" := by
  unfold Form
  decide +kernel

theorem correct_iff (w : Scores) : Correct w ↔ Faithful w := by
  constructor
  · intro k
    rw [← three_tests examples.1 examples.2]
    unfold Correct at k
    simp only [Passes,k]
    exact target examples.1 examples.2
  · intro h s e k f u
    unfold Emits
    rw [equal_plans h]

-- connects: Panini.Whole.ScoreForms | Panini.Whole.StakeContest | complete | Three presence or absence checks on one noun and count decide the agreement of all words across both inflection families and every frame.
theorem complete {s : Bool} {e : Entry} {k : Nat} {x y : String}
    (a : Form s e k .gen x) (b : Form s e k .acc y) (w : Scores) :
    Passes (contest.ranked w) s e k x y ↔ Correct w := by
  rw [three_tests a b,correct_iff]

theorem full_histories (w : Scores) :
    Correct w ↔ ∀ s (i : Context Frame),
      (grammar (contest.ranked w).plan s).run i = (grammar reference.plan s).run i := by
  constructor
  · intro h s i
    rw [equal_plans ((correct_iff w).mp h)]
  · intro h s e k f u
    unfold Emits Pass.outputs
    rw [h]

def showWords (p : Test Frame) :=
  [first,second,third].map fun f => (grammar p.plan false).outputs ⟨f,gold,1⟩

theorem demonstration :
    showWords reference = [["dhanasya"],["dhanam","dhanasya"],["dhanam"]] ∧
    showWords (contest.ranked (scores 0 1 1 2)) = showWords reference ∧
    showWords (contest.ranked (scores 0 2 4 3)) = showWords reference ∧
    showWords (contest.ranked (scores 0 0 0 0)) =
      [["dhanam","dhanasya"],["dhanam","dhanasya"],["dhanam","dhanasya"]] := by
  decide +kernel

end Panini.Whole.Stake
