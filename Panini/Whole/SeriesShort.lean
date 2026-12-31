import Panini.Whole.SeriesClue

/-!
# A bounded test for unbounded sequences

Use the first clause plus the first different clue, if any. A third
distinct clue is a short certificate of incompatibility. Keep the real
length when counting histories. We do not assume the sequence is valid.
-/

namespace Panini.Whole.Series
open Hearing
open Sight (Sentence)

def extra (u : Sentence) (us : List Sentence) : List Sentence :=
  match us.find? (fun v => clue v != clue u) with
  | none => []
  | some v =>
    match us.find? (fun w => clue w != clue u && clue w != clue v) with
    | none => [v]
    | some w => [v,w]

theorem take (u : Sentence) (us : List Sentence) :
    extra u us ⊆ us ∧ (extra u us).length ≤ 2 := by
  unfold extra
  split
  · simp
  · rename_i v h
    have m := List.mem_of_find?_eq_some h
    split
    · simp [List.cons_subset,m]
    · rename_i w t
      simp [List.cons_subset,m,List.mem_of_find?_eq_some t]

theorem same_seeds {v u : Sentence} (d : clue v = clue u) (p : Pair) :
    p ∈ seeds v ↔ p ∈ seeds u := by simp only [seed_iff,exchange d]

theorem enough (u : Sentence) (us : List Sentence) (p : Pair) (h : p ∈ seeds u) :
    (∀ v ∈ extra u us, p ∈ seeds v) ↔ ∀ v ∈ us, p ∈ seeds v := by
  refine ⟨?_,fun k v m => k v ((take u us).1 m)⟩
  unfold extra
  split
  · rename_i e
    intro _ v m
    have d := List.find?_eq_none.mp e v m
    simp at d
    exact (same_seeds d p).mpr h
  · rename_i v e
    have d : clue u ≠ clue v := Ne.symm (by simpa using List.find?_some e)
    split
    · rename_i g
      intro k w m
      have b := List.find?_eq_none.mp g w m
      by_cases f : clue w = clue u
      · exact (same_seeds f p).mpr h
      have a : clue w = clue v := by simpa [f] using b
      exact (same_seeds a p).mpr (k v (by simp))
    · rename_i w g
      intro k
      have b : clue w ≠ clue u ∧ clue w ≠ clue v := by simpa using List.find?_some g
      exact False.elim ((third h (k v (by simp)) (k w (by simp)) d).elim b.1 b.2)

theorem reduce (u : Sentence) (us : List Sentence) :
    observed u (extra u us) = observed u us := by
  apply List.filter_congr
  intro p h
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true,List.contains_iff_mem,enough u us p h]

theorem two (u : Sentence) (us : List Sentence)
    (h : observed u us ≠ []) : (extra u us).length ≤ 1 := by
  obtain ⟨p,k⟩ := List.exists_mem_of_ne_nil _ h
  have m : ∀ w ∈ u::us, p ∈ seeds w := by simpa only [seed_iff] using (observe ..).mp k
  unfold extra
  split
  · decide
  · rename_i v e
    split
    · simp
    · rename_i w g
      have b : clue w ≠ clue u ∧ clue w ≠ clue v := by simpa using List.find?_some g
      have d : clue u ≠ clue v := Ne.symm (by simpa using List.find?_some e)
      rw [List.forall_mem_cons] at m
      exact False.elim ((third m.1 (m.2 _ (List.mem_of_find?_eq_some e))
        (m.2 _ (List.mem_of_find?_eq_some g)) d).elim b.1 b.2)

def quick (u : Sentence) (us : List Sentence) :=
  ((observed u (extra u us)).map fun p => if free p then 2 ^ (us.length+1) else 1).sum

-- connects: Panini.Whole.SeriesClue | Panini.Whole.SeriesTotal | count_all | The full sequence length and at most three actual clauses suffice for the exact count, even on inconsistent input.
theorem count_all (u : Sentence) (us : List Sentence) :
    quick u us = (explanations u us).length := by rw [fast,quick,reduce,total]

theorem refute (u : Sentence) (us : List Sentence)
    (h : ¬ ∃ x y l, Tells x y (u::us) l) :
    ∃ vs ⊆ us, vs.length ≤ 2 ∧ ¬ ∃ x y l, Tells x y (u::vs) l := by
  refine ⟨extra u us,(take u us).1,(take u us).2,?_⟩
  rwa [← progress,reduce,progress]

end Panini.Whole.Series
