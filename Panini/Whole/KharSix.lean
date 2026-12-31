import Panini.Whole.KharFive

/-!
# Full-set tests versus isolated positive outcomes
-/

namespace Panini.Whole.Khar.Edge

theorem dominated (p : Policy) (h : ¬Observable p) :
    ∃ q, ¬ Equivalent p q ∧ ∀ i, (grammar p).outputs i ⊆ (grammar q).outputs i := by
  let q : Policy := ⟨p.early,representative (larger (behavior p.late))⟩
  refine ⟨q,?_,?_⟩
  · intro e
    have v := congrArg Prod.snd ((equivalence ..).mp e)
    change behavior p.late = behavior (representative (larger (behavior p.late))) at v
    rw [realized] at v
    apply h
    rw [Observable,v]
    unfold larger
    cases (behavior p.late).overlap <;> simp [Maximal,extend]
  · intro i
    cases j : next i with
    | none =>
      rw [ordinary p j,ordinary q j]
      exact List.Subset.refl _
    | some u =>
      rw [hard p j,hard q j]
      exact List.map_subset _ (includes p.late u)

def Sufficient (xs : List Ru.Site) :=
  ∀ p q, (∀ i ∈ xs, (grammar p).outputs i = (grammar q).outputs i) → Equivalent p q

def simple (xs : List Ru.Site) := xs.filter fun i => (next i).isNone
def complex (xs : List Ru.Site) := xs.filterMap next

theorem partition (xs : List Ru.Site) :
    (simple xs).length + (complex xs).length = xs.length := by
  unfold simple complex
  induction xs with
  | nil => rfl
  | cons i l ih => cases h : next i <;> simp [h] <;> omega

theorem late_tests {xs : List Ru.Site} (f : Sufficient xs) :
    Khar.Sufficient (complex xs) := by
  intro p q h
  let a : Policy := ⟨Ru.chosen,p⟩
  let b : Policy := ⟨Ru.chosen,q⟩
  have e : Equivalent a b := by
    apply f
    intro i k
    cases j : next i with
    | none => rw [ordinary _ j,ordinary _ j]
    | some u => exact (after _ _ j).mpr (h u (List.mem_filterMap.mpr ⟨i,k,j⟩))
  exact (Khar.equivalence ..).mpr (congrArg Prod.snd ((equivalence ..).mp e))

theorem early_tests {xs : List Ru.Site} (f : Sufficient xs) :
    2 ≤ (simple xs).length := by
  let g (i : Ru.Site) := (Ru.grammar Ru.chosen).outputs i
  have j (i : Ru.Site) : g i ≠ [] := by
    obtain ⟨t,w,k⟩ := ((Ru.grammar Ru.chosen).progress i).mp trivial
    exact List.ne_nil_of_mem (((Ru.grammar Ru.chosen).realizes i w).mpr ⟨t,k⟩)
  let ys := (simple xs).map fun i => (i,(g i).head (j i))
  have a : Ru.Fits Ru.chosen ys := by
    intro i w h
    obtain ⟨v,_,e⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact List.head_mem (j _)
  have b : Ru.Determines ys Ru.chosen := by
    intro q h
    let p₁ : Policy := ⟨Ru.chosen,tie⟩
    let p₂ : Policy := ⟨q,tie⟩
    have e : Equivalent p₁ p₂ := by
      apply f
      intro i k
      cases n : next i with
      | none =>
        have m : (i,(g i).head (j i)) ∈ ys :=
          List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨k,by simp [n]⟩,rfl⟩
        rw [ordinary _ n,ordinary _ n]
        exact (Ru.all_or_nothing ..).mp ⟨_,a i _ m,h i _ m⟩
      | some u => rw [hard _ n,hard _ n]
    exact (Ru.equivalence ..).mpr (congrArg Prod.fst ((equivalence ..).mp e))
  simpa [ys] using Ru.lower_bound a b


def trials := aTest :: hashTest :: panels.map (fun t => site "vṛkṣ" (witness t))

theorem six :
    Sufficient trials ∧ trials.length = 6 ∧ ∀ xs, Sufficient xs → 6 ≤ xs.length := by
  refine ⟨?_,rfl,?_⟩
  · intro p q f
    have g : Khar.Equivalent p.late q.late := by
      apply Khar.four.1
      intro i j
      obtain ⟨u,h,rfl⟩ := List.mem_map.mp j
      have k : Ru.zone (some (witness u).right) = .hard := by cases u <;> decide
      apply (after _ _ (enters "vṛkṣ" _ k)).mp
      exact f _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨u,h,rfl⟩)))
    refine (equivalence ..).mpr (Prod.ext ((early ..).mp ?_) ((Khar.equivalence ..).mp g))
    exact ⟨f _ List.mem_cons_self,f _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  · intro xs f
    have j := early_tests f
    have h := Khar.four.2.2 _ (late_tests f)
    rw [← partition]
    omega

end Panini.Whole.Khar.Edge
