import Panini.Markers
import Panini.Minimum

/-!
# The first available closing marker

Markers need not be distinct or sorted. Whenever a label occurs exactly once,
aL supplies a later marker. Moving past a class that excludes the next
label forces a strict increase in the first available closing position.
-/

namespace Panini

/-- Least marked position strictly after i, or zero when there is none. -/
noncomputable def nextCut (marks : List Nat) (i : Nat) : Nat :=
  (marks.filter fun k => decide (i < k)).min?.getD 0

theorem nextCut_spec {marks : List Nat} {i m : Nat} (hm : m ∈ marks) (h : i < m) :
    nextCut marks i ∈ marks ∧ i < nextCut marks i ∧ nextCut marks i ≤ m := by
  let later := marks.filter fun k => decide (i < k)
  have hm' : m ∈ later := List.mem_filter.mpr ⟨hm, decide_eq_true h⟩
  change later.min?.getD 0 ∈ marks ∧ i < later.min?.getD 0 ∧ later.min?.getD 0 ≤ m
  cases e : later.min? with
  | none => exact (List.ne_nil_of_mem hm' (List.min?_eq_none_iff.mp e)).elim
  | some k =>
    have pick (a b : Nat) : min a b = a ∨ min a b = b := by omega
    obtain ⟨hk, least⟩ := (List.min?_eq_some_iff Nat.le_refl pick (fun _ _ _ => Nat.le_min)).mp e
    obtain ⟨mem, lt⟩ := List.mem_filter.mp hk
    exact ⟨mem, of_decide_eq_true lt, least m hm'⟩

private theorem single_cut {xs : List Sound} {marks : List Nat}
    (used : ∀ c ∈ inventory, Marked xs marks (denote c)) {x : Sound} (sx : Single xs x) :
    nextCut marks (xs.idxOf x) ∈ marks ∧ xs.idxOf x < nextCut marks (xs.idxOf x) := by
  obtain ⟨_, m, hm, body⟩ := used (.a, 14) (by decide)
  obtain ⟨i, _, him, oi⟩ := (body x).mp (aL_all x)
  have first := idx_occurs_of_mem (List.mem_of_getElem? (i := i) oi)
  rw [sx _ _ oi first] at him
  have hs := nextCut_spec hm him
  exact ⟨hs.1, hs.2.1⟩

theorem cut_mem {xs : List Sound} {marks : List Nat}
    (used : ∀ c ∈ inventory, Marked xs marks (denote c)) {x : Sound} (sx : Single xs x) :
    nextCut marks (xs.idxOf x) ∈ marks :=
  (single_cut used sx).1

theorem cut_after {xs : List Sound} {marks : List Nat}
    (used : ∀ c ∈ inventory, Marked xs marks (denote c)) {x : Sound} (sx : Single xs x) :
    xs.idxOf x < nextCut marks (xs.idxOf x) :=
  (single_cut used sx).2

set_option linter.constructorNameAsVariable false in
theorem cut_lt {xs : List Sound} {marks : List Nat} {i j : Nat} {x y : Sound} {c : Code}
    (enc : Marked xs marks (denote c)) (inX : denote c x) (outY : ¬ denote c y)
    (sx : Single xs x) (ox : Occurs xs x i) (oy : Occurs xs y j) (lt : i < j)
    (after : j < nextCut marks j) : nextCut marks i < nextCut marks j := by
  obtain ⟨lo, hi, hm, body⟩ := enc
  obtain ⟨k, hk, kh, ok⟩ := (body x).mp inX
  have eq := sx _ _ ok ox
  subst k
  have le : hi ≤ j := Nat.le_of_not_gt fun hj =>
    outY ((body y).mpr ⟨j, Nat.le_trans hk (Nat.le_of_lt lt), hj, oy⟩)
  exact Nat.lt_of_le_of_lt (Nat.le_trans (nextCut_spec hm kh).2.2 le) after

end Panini
