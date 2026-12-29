import Panini.Frontier

/-!
# The two possible orientations in a short sound table

Partition some sounds into four large classes, in traditional order.
In a competitor of length at most 51, at least one member of each
occurs only once. The three intervals aM, haŚ and jhaY each contain
one adjacent pair of the four representatives. Their consecutive
overlaps force either the original order or its complete reversal.
We do not assume that the whole lists have one of these two orders.
-/

namespace Panini.Orientation
variable {xs : List Sound}

private theorem singleton (ok : Realizes xs) (short : xs.length ≤ 51)
    (ds : List Sound) (hd : (Sound.h :: ds).Nodup) (hl : 9 ≤ ds.length) :
    ∃ x ∈ ds, Single xs x := by
  apply Classical.byContradiction
  intro none
  have ge := length_le_of_repeats sounds_drop_last_nodup
    (fun x _ => covers_sounds ok x) hd (by
      intro label h
      rcases List.mem_cons.mp h with rfl | member
      · exact h_must_repeat ok
      · exact fun single => none ⟨label,member,single⟩)
  rw [List.length_dropLast, sounds_length, List.length_cons] at ge
  omega

private theorem inside {a b : Nat} {x : Sound} {c : Code}
    (ok : Realizes xs) (sx : Single xs x) (hc : denote c x)
    (h : ∀ z, denote c z ↔ ∃ i, a ≤ i ∧ i < b ∧ Occurs xs z i) :
    a ≤ xs.idxOf x ∧ xs.idxOf x < b := by
  obtain ⟨i, lo, hi, occ⟩ := (h x).mp hc
  rw [← sx i _ occ (idx_occurs_of_mem (covers_sounds ok x))]
  exact ⟨lo, hi⟩

private theorem outside {a b : Nat} {x : Sound} {c : Code}
    (ok : Realizes xs) (hc : ¬ denote c x)
    (h : ∀ z, denote c z ↔ ∃ i, a ≤ i ∧ i < b ∧ Occurs xs z i) :
    xs.idxOf x < a ∨ b ≤ xs.idxOf x := by
  by_cases low : xs.idxOf x < a
  · exact Or.inl low
  · right
    exact Nat.le_of_not_gt fun gt => hc ((h x).mpr
      ⟨_, Nat.le_of_not_gt low, gt, idx_occurs_of_mem (covers_sounds ok x)⟩)

theorem order (ok : Realizes xs) {vowel middle voiced voiceless : Sound}
    (hv : vowel ∈ decode .a 4) (hm : middle ∈ decode .y 7)
    (hj : voiced ∈ decode .jh 10) (hk : voiceless ∈ decode .kh 12)
    (sv : Single xs vowel) (sm : Single xs middle) (sj : Single xs voiced) (sk : Single xs voiceless) :
    (xs.idxOf vowel < xs.idxOf middle ∧ xs.idxOf middle < xs.idxOf voiced ∧ xs.idxOf voiced < xs.idxOf voiceless) ∨
    (xs.idxOf vowel > xs.idxOf middle ∧ xs.idxOf middle > xs.idxOf voiced ∧ xs.idxOf voiced > xs.idxOf voiceless) := by
  have vv : ∀ x ∈ decode .a 4, denote (.a,7) x ∧ ¬ denote (.h,10) x := by decide
  have mm : ∀ x ∈ decode .y 7, denote (.a,7) x ∧ denote (.h,10) x ∧
      ¬ denote (.jh,12) x := by decide
  have jj : ∀ x ∈ decode .jh 10, ¬ denote (.a,7) x ∧ denote (.h,10) x ∧
      denote (.jh,12) x := by decide
  have kk : ∀ x ∈ decode .kh 12, ¬ denote (.h,10) x ∧ denote (.jh,12) x := by decide
  obtain ⟨_, _, w⟩ := ok (.a,7) (by decide)
  obtain ⟨_, _, y⟩ := ok (.h,10) (by decide)
  obtain ⟨_, _, z⟩ := ok (.jh,12) (by decide)
  have v1 := inside ok sv (vv vowel hv).1 w
  have m1 := inside ok sm (mm middle hm).1 w
  have j1 := outside ok (jj voiced hj).1 w
  have v2 := outside ok (vv vowel hv).2 y
  have m2 := inside ok sm (mm middle hm).2.1 y
  have j2 := inside ok sj (jj voiced hj).2.1 y
  have k2 := outside ok (kk voiceless hk).1 y
  have m3 := outside ok (mm middle hm).2.2 z
  have j3 := inside ok sj (jj voiced hj).2.2 z
  have k3 := inside ok sk (kk voiceless hk).2 z
  omega

-- coverage: 1.1.71 | dichotomy | For the 41 fixed interval classes, every sound layout up to 51 places has single representatives of four groups in one of two orders.
-- connects: Panini.Inventory | Panini.Budget | dichotomy | In every representation of length at most 51 the 41 target sets force single representatives of four groups in one of two orientations.
theorem dichotomy (ok : Realizes xs) (short : xs.length ≤ 51) :
    ∃ vowel middle voiced voiceless : Sound, vowel ∈ decode .a 4 ∧ middle ∈ decode .y 7 ∧
      voiced ∈ decode .jh 10 ∧ voiceless ∈ decode .kh 12 ∧
      Single xs vowel ∧ Single xs middle ∧ Single xs voiced ∧ Single xs voiceless ∧
        ((xs.idxOf vowel < xs.idxOf middle ∧ xs.idxOf middle < xs.idxOf voiced ∧ xs.idxOf voiced < xs.idxOf voiceless) ∨
        (xs.idxOf vowel > xs.idxOf middle ∧ xs.idxOf middle > xs.idxOf voiced ∧ xs.idxOf voiced > xs.idxOf voiceless)) := by
  obtain ⟨vowel,hv,sv⟩ := singleton ok short (decode .a 4) (by decide) (by decide)
  obtain ⟨middle,hm,sm⟩ := singleton ok short (decode .y 7) (by decide) (by decide)
  obtain ⟨voiced,hj,sj⟩ := singleton ok short (decode .jh 10) (by decide) (by decide)
  obtain ⟨voiceless,hk,sk⟩ := singleton ok short (decode .kh 12) (by decide) (by decide)
  exact ⟨vowel,middle,voiced,voiceless,hv,hm,hj,hk,sv,sm,sj,sk,order ok hv hm hj hk sv sm sj sk⟩

end Panini.Orientation
