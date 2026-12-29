import Panini.ElevenMinimum
import Panini.Width

/-!
# Sound and cut budgets for the 41 literal classes

A layout fits a pair of budgets when it uses no more than the stated
number of sound slots and cut positions. No condition is imposed on
the relative locations of the classes or the assignments of intervals.
-/

namespace Panini.Design
open Tradeoff

inductive Layout where
  | traditional | thirteen | twelve | eleven
  deriving DecidableEq, Repr

def Layout.word : Layout → List Sound
  | .traditional => sounds
  | .thirteen => thirteenSounds
  | .twelve => twelveSounds
  | .eleven => elevenSounds

def Layout.cuts : Layout → List Nat
  | .traditional => ends
  | .thirteen => thirteenEnds
  | .twelve => twelveEnds
  | .eleven => elevenEnds

theorem Layout.correct (d : Layout) : Represents d.word d.cuts := by
  cases d
  · exact traditional_represents
  · exact thirteen_represents
  · exact twelve_represents
  · exact eleven_represents

def Fits (slots cuts : Nat) : Prop :=
  ∃ xs ms, Represents xs ms ∧ xs.length ≤ slots ∧ ms.length ≤ cuts

def within (slots cuts : Nat) : Prop :=
  (43 ≤ slots ∧ 14 ≤ cuts) ∨ (45 ≤ slots ∧ 13 ≤ cuts) ∨
  (49 ≤ slots ∧ 12 ≤ cuts) ∨ (58 ≤ slots ∧ 11 ≤ cuts)

private theorem room {slots cuts : Nat} (d : Layout)
    (s : d.word.length ≤ slots) (c : d.cuts.length ≤ cuts) : Fits slots cuts :=
  ⟨_, _, d.correct, s, c⟩

private theorem enough {slots cuts : Nat} (h : within slots cuts) : Fits slots cuts := by
  rcases h with h|h|h|h
  · exact room .traditional h.1 h.2
  · exact room .thirteen h.1 h.2
  · exact room .twelve h.1 h.2
  · exact room .eleven h.1 h.2

-- coverage: 1.1.71 | fits_iff | For all sound and cut budgets, a layout exists precisely if both budgets cover one of four explicit lists.
-- connects: Panini.ElevenMinimum | Panini.TwelveMinimum | fits_iff | Combine the two tightest cut budgets with the traditional and thirteen-cut bounds.
theorem fits_iff (slots cuts : Nat) : Fits slots cuts ↔ within slots cuts := by
  refine ⟨?_, enough⟩
  rintro ⟨xs,ms,ok,hs,hc⟩
  have := unrestricted_markers ok
  have := minimum_length ok.realizes
  have := Frontier.thirteen_lower_bound ok
  have := TwelveMinimum.lower ok
  have := ElevenMinimum.lower ok
  unfold within
  omega

/-- Tight budgets are the minimal feasible points in the product order. -/
def Efficient (slots cuts : Nat) : Prop :=
  Fits slots cuts ∧ ∀ s c, Fits s c → s ≤ slots → c ≤ cuts → s = slots ∧ c = cuts

-- coverage: 1.1.71 | efficient_iff | Exactly four pairs of budgets are feasible with neither resource reducible without increasing the other.
-- connects: Panini.Width | Panini.Frontier | efficient_iff | The incomparable-class obstruction and the first cut saving enter the full classification of efficient sizes.
theorem efficient_iff (slots cuts : Nat) :
    Efficient slots cuts ↔
      (slots = 43 ∧ cuts = 14) ∨ (slots = 45 ∧ cuts = 13) ∨
      (slots = 49 ∧ cuts = 12) ∨ (slots = 58 ∧ cuts = 11) := by
  unfold Efficient
  simp only [fits_iff, within]
  constructor
  · rintro ⟨valid,minimal⟩
    have h₁ := minimal 43 14 (by decide)
    have h₂ := minimal 45 13 (by decide)
    have h₃ := minimal 49 12 (by decide)
    have h₄ := minimal 58 11 (by decide)
    omega
  · intro h
    exact ⟨by omega, by intros; omega⟩

/-- Pick a layout using the fewest sounds for a cut allowance. -/
def withCuts (n : Nat) : Option Layout :=
  if 14 ≤ n then some .traditional else if 13 ≤ n then some .thirteen
  else if 12 ≤ n then some .twelve else if 11 ≤ n then some .eleven else none

theorem choose_iff (slots cuts : Nat) : Fits slots cuts ↔
    ∃ d, withCuts cuts = some d ∧ d.word.length ≤ slots := by
  rw [fits_iff]
  unfold within withCuts
  repeat' split
  · simp
    change _ ↔ 43 ≤ slots
    omega
  · simp
    change _ ↔ 45 ≤ slots
    omega
  · simp
    change _ ↔ 49 ≤ slots
    omega
  · simp
    change _ ↔ 58 ≤ slots
    omega
  · simp
    omega

/-- Ties favor the shorter sound list. The two prices can be scaled to
encode any nonnegative rational rate, including zero. -/
def cheapest (soundPrice cutPrice : Nat) : Layout :=
  if cutPrice ≤ 2 * soundPrice then .traditional
  else if cutPrice ≤ 4 * soundPrice then .thirteen
  else if cutPrice ≤ 9 * soundPrice then .twelve
  else .eleven

def cost (d : Layout) (a b : Nat) := d.word.length * a + d.cuts.length * b

private theorem among_four (a b : Nat) (d : Layout) :
    cost (cheapest a b) a b ≤ cost d a b := by
  have h₁ : cost .traditional a b = 43*a + 14*b := rfl
  have h₂ : cost .thirteen a b = 45*a + 13*b := rfl
  have h₃ : cost .twelve a b = 49*a + 12*b := rfl
  have h₄ : cost .eleven a b = 58*a + 11*b := rfl
  unfold cheapest
  repeat' split
  all_goals cases d <;> omega

-- coverage: 1.1.71 | global_minimum | The four-way price rule minimizes total weighted cost over all representations for arbitrary natural sound and cut prices.
-- connects: Panini.Tradeoff | Panini.ElevenMinimum | global_minimum | An explicit choice of layout is optimal against every competing assignment of intervals.
theorem global_minimum (a b : Nat) {xs ms} (ok : Represents xs ms) :
    cost (cheapest a b) a b ≤ xs.length * a + ms.length * b := by
  have budget := (fits_iff xs.length ms.length).mp ⟨_,_,ok,Nat.le_refl _,Nat.le_refl _⟩
  have compare (d : Layout) (hs : d.word.length ≤ xs.length) (hc : d.cuts.length ≤ ms.length) :
      cost (cheapest a b) a b ≤ xs.length * a + ms.length * b :=
    Nat.le_trans (among_four a b d) (Nat.add_le_add (Nat.mul_le_mul_right a hs) (Nat.mul_le_mul_right b hc))
  rcases budget with h|h|h|h
  · exact compare .traditional h.1 h.2
  · exact compare .thirteen h.1 h.2
  · exact compare .twelve h.1 h.2
  · exact compare .eleven h.1 h.2

end Panini.Design
