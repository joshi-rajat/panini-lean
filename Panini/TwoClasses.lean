import Panini.Minimum

/-!
# Why the three-class obstruction is smallest possible

Any two subsets of a finite alphabet can be represented simultaneously
without repeating a sound. Place the four membership patterns in the
order 10, 11, 01, 00. Each class then occupies two consecutive blocks.
Empty blocks and equal classes are allowed.
-/

namespace Panini

/-- A permutation realizing arbitrary predicates P and Q as intervals. -/
theorem any_two_classes {α : Type} {universeList : List α}
    (full : ∀ x, x ∈ universeList) (P Q : α → Prop) :
    ∃ xs : List α, xs.Perm universeList ∧ Encodes xs P ∧ Encodes xs Q := by
  classical
  let testP := fun x => decide (P x)
  let testQ := fun x => decide (Q x)
  let yesP := universeList.filter testP
  let noP := universeList.filter (fun x => !testP x)
  let onlyP := yesP.filter (fun x => !testQ x)
  let both := yesP.filter testQ
  let onlyQ := noP.filter testQ
  let neither := noP.filter (fun x => !testQ x)
  have splitP : (onlyP ++ both).Perm yesP :=
    List.perm_append_comm.trans (List.filter_append_perm testQ yesP)
  have splitOther : (onlyQ ++ neither).Perm noP := List.filter_append_perm testQ noP
  refine ⟨(onlyP ++ both) ++ (onlyQ ++ neither),
    (splitP.append splitOther).trans (List.filter_append_perm testP universeList), ?_, ?_⟩
  · refine ⟨0, (onlyP ++ both).length, fun x => ?_⟩
    unfold Occurs
    rw [← mem_slice_iff, List.take_left, List.drop_zero, splitP.mem_iff]
    simp [yesP, testP, full]
  · rw [List.append_assoc onlyP both, ← List.append_assoc both onlyQ,
        ← List.append_assoc onlyP (both ++ onlyQ)]
    refine ⟨onlyP.length, (onlyP ++ (both ++ onlyQ)).length, fun x => ?_⟩
    unfold Occurs
    rw [← mem_slice_iff, List.take_left, List.drop_left]
    by_cases h : P x <;> simp [both, onlyQ, yesP, noP, testP, testQ, full, h]

/-- Any two codes admit a full, duplicate-free listing of the 42 sounds. -/
theorem any_two_codes (p q : Code) :
    ∃ xs : List Sound, xs.Nodup ∧ (∀ x, x ∈ xs) ∧
      Encodes xs (denote p) ∧ Encodes xs (denote q) := by
  obtain ⟨xs, perm, hp, hq⟩ := any_two_classes mem_sounds_dropLast (denote p) (denote q)
  exact ⟨xs, perm.symm.nodup sounds_drop_last_nodup,
    fun x => perm.mem_iff.mpr (mem_sounds_dropLast x), hp, hq⟩

/-- Every listing realizing these classes must have at least two h's. -/
def ForcesH (codes : List Code) : Prop :=
  ∀ xs : List Sound, (∀ c ∈ codes, Encodes xs (denote c)) → ¬ Single xs .h

/-- All lists of fewer than three codes fit into a pair, allowing padding. -/
private theorem fit_pair (cs : List Code) (small : cs.length < 3) :
    ∃ p q : Code, ∀ c ∈ cs, c = p ∨ c = q := by
  match cs with
  | [] => exact ⟨(.a, 1), (.a, 1), by simp⟩
  | [p] => exact ⟨p, p, by simp⟩
  | [p, q] => exact ⟨p, q, by simp⟩
  | _ :: _ :: _ :: _ =>
    simp at small
    omega

theorem forces_h_minimum {cs : List Code} (force : ForcesH cs) : 3 ≤ cs.length := by
  apply Nat.le_of_not_lt
  intro small
  obtain ⟨p, q, fit⟩ := fit_pair cs small
  obtain ⟨xs, nd, _, hp, hq⟩ := any_two_codes p q
  refine force xs ?_ (single_of_nodup nd .h)
  intro c hc
  rcases fit c hc with rfl | rfl
  · exact hp
  · exact hq

/-- This three-element subfamily of the inventory attains the lower bound. -/
theorem forcing_triple_minimal :
    ∃ cs : List Code, (∀ c ∈ cs, c ∈ inventory) ∧ ForcesH cs ∧ cs.length = 3 ∧
      ∀ other, ForcesH other → cs.length ≤ other.length := by
  refine ⟨[(.a, 5), (.h, 10), (.«ś», 14)], by decide, ?_, rfl,
    fun _ force => forces_h_minimum force⟩
  intro xs encode
  exact three_classes_force_h (encode _ (by simp)) (encode _ (by simp)) (encode _ (by simp))

end Panini
