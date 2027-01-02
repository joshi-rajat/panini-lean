import Panini.Whole.DeclChart

/-!
# When distinct segmentations must give distinct readings

One spelling may have several tags. What matters for distinguishing
two cuts of the same input is whether the same tag could be read at
both cuts. This condition is checked separately for initial and later
segments. No equality test on tags is required.
-/

namespace Panini.Whole.DeclChartUnique

variable {α : Type}

private theorem combine {xs : List α} {ys : List (List α)}
    (hx : xs.Nodup) (hy : ys.Nodup) :
    (xs.flatMap fun x => ys.map (x :: ·)).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x _
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun h e => h (List.cons.inj e).2) hy
  · refine List.Pairwise.imp ?_ hx
    intro x y h u hu v hv
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
    exact fun e => h (List.cons.inj e).1

/-- The first tag forces the cut. At that cut the scanner and the
recursive suffix reader both return lists without repetitions. -/
theorem unique (scan : Bool → String → List α)
    (nd : ∀ first w, (scan first w).Nodup)
    (prefixes : ∀ first (p q : List Char) x,
      x ∈ scan first (String.mk p) → x ∈ scan first (String.mk q) → p <+: q → p = q)
    (first : Bool) (cs : List Char) : (DeclChart.read scan first cs).Nodup := by
  cases cs with
  | nil => simp [DeclChart.read]
  | cons c cs =>
    rw [DeclChart.read,DeclChart.step]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro i hi
      have le := Nat.le_of_lt_succ (List.mem_range.mp hi)
      rw [DeclChart.entry scan cs i le]
      exact combine (nd _ _) (unique scan nd prefixes false (cs.drop i))
    · refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
      intro i j _ hj lt u hu v hv
      obtain ⟨x,hx,ux⟩ := List.mem_flatMap.mp hu
      obtain ⟨y,hy,vy⟩ := List.mem_flatMap.mp hv
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ux
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp vy
      intro e
      have xy := (List.cons.inj e).1
      subst y
      have cut := prefixes first _ _ x hx hy
        (List.cons_prefix_cons.mpr ⟨rfl,List.take_prefix_take_left (Nat.le_of_lt lt)⟩)
      have eq := congrArg List.length (List.cons.inj cut).2
      have le := Nat.le_of_lt_succ (List.mem_range.mp hj)
      simp only [List.length_take] at eq
      omega
termination_by cs.length
decreasing_by simp; omega

end Panini.Whole.DeclChartUnique
