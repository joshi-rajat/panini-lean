import Panini.Whole.ThreeTests

/-!
# Why two contexts cannot suffice for this score family

Even inspecting every complete noun history in two fixed verbal
frames leaves at least one incorrect scoring indistinguishable.
The observer does not see scores or which candidate rules tied.
-/

namespace Panini.Whole.Stake
open Batch Cases Nouns Certified.Genitives
open B063 (Case Count)

inductive Scene where
  | plain | prefixed | text
  deriving DecidableEq

def scene (f : Frame) :=
  if f.preverbs = [] then
    if f.text = .brahmana then Scene.text else .plain
  else .prefixed

def faulty : Scene → Scores
  | .plain => scores 1 1 1 2
  | .prefixed => scores 0 1 0 2
  | .text => scores 0 1 1 1

theorem fails (j : Scene) : ¬Correct (faulty j) := by
  rw [correct_iff]
  unfold Faithful
  cases j <;> decide

theorem hidden {j : Scene} {f : Frame} (h : scene f ≠ j) (c : Case) :
    Result (faulty j) f c ↔ Intends f c := by
  by_cases d : DivObject f
  · have o : Object f := ⟨d.1,d.2.1⟩
    cases j <;> by_cases b : f.preverbs = [] <;> by_cases a : f.text = .brahmana <;>
      simp [scene,b,a] at h <;>
      simp [Result,Won,Competing,Offers,Top,faulty,scores,d,o,b,a,Intends,Choice,
        Opens,Keeps,or_comm,or_left_comm,or_assoc]
  · simp [Result,Won,Competing,Offers,Top,Intends,Choice,d]

def SameAt (w : Scores) (f : Frame) :=
  ∀ s e k, (grammar (contest.ranked w).plan s).run ⟨f,e,k⟩ =
    (grammar reference.plan s).run ⟨f,e,k⟩

theorem misses {j : Scene} {f : Frame} (h : scene f ≠ j) : SameAt (faulty j) f := by
  have matching (n : Count) (c : Case) :
      (contest.ranked (faulty j)).allows (canonical f n c) ↔
      reference.allows (canonical f n c) :=
    (result ..).trans ((hidden h c).trans (intends ..).symm)
  have rows : (contest.ranked (faulty j)).plan.rows f = reference.plan.rows f := by
    funext n
    simp only [Test.plan]
    apply List.filter_congr
    intro c _
    rw [Bool.eq_iff_iff,Test.agrees,Test.agrees]
    exact matching _ _
  intro s e k
  have q : queries (contest.ranked (faulty j)).plan ⟨f,e,k⟩ =
      queries reference.plan ⟨f,e,k⟩ := by
    simp only [queries,rows]
  simp only [grammar,Pass.chain,selection,q]

theorem omitted (x y : Scene) : ∃ z, x ≠ z ∧ y ≠ z := by
  cases x <;> cases y <;>
    first
    | (refine ⟨.plain,?_⟩; decide)
    | (refine ⟨.prefixed,?_⟩; decide)
    | (refine ⟨.text,?_⟩; decide)

-- connects: Panini.Whole.ThreeTests | Panini.Whole.Context | insufficient | Every pair of frames admits an incorrect score assignment that agrees on all their complete histories for every entry, spelling and count.
theorem insufficient (f g : Frame) :
    ∃ w, ¬Correct w ∧ SameAt w f ∧ SameAt w g := by
  obtain ⟨j,h,k⟩ := omitted (scene f) (scene g)
  exact ⟨faulty j,fails j,misses h,misses k⟩

end Panini.Whole.Stake
