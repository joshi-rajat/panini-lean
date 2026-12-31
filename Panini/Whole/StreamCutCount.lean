import Panini.Whole.StreamCutOrder

/-!
# Every subset works, and no division is counted twice

The exponential list defines what is counted. The executable count
only tests the complete spelling and its individual boundaries.
-/

namespace Panini.Whole.StreamCut

def choose : List Nat → List (List Nat)
  | [] => [[]]
  | i::is => let rest := choose is; rest ++ rest.map (i :: ·)

theorem selected (l xs : List Nat) : l ∈ choose xs ↔ l.Sublist xs := by
  induction xs generalizing l with
  | nil => simp [choose]
  | cons x xs ih =>
    simp only [choose,List.mem_append,List.mem_map,List.sublist_cons_iff,ih]
    exact or_congr Iff.rfl ⟨fun ⟨r,k,t⟩ => ⟨r,t.symm,k⟩,fun ⟨r,t,k⟩ => ⟨r,k,t.symm⟩⟩

theorem no_duplicates (xs : List Nat) (h : xs.Nodup) : (choose xs).Nodup := by
  induction xs with
  | nil => simp [choose]
  | cons x xs ih =>
    obtain ⟨ne,d⟩ := List.nodup_cons.mp h
    rw [choose,List.Nodup,List.pairwise_append]
    refine ⟨ih d,?_,?_⟩
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (by intro a b k e; exact k (List.cons.inj e).2) (ih d)
    · intro a g b k eq
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp k
      subst a
      exact ne (((selected ..).mp g).subset List.mem_cons_self)

theorem size (xs : List Nat) : (choose xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [choose,ih,Nat.pow_succ,Nat.mul_two]

theorem inclusion {xs ys : List Nat} (u : xs.Pairwise (· < ·)) (v : ys.Pairwise (· < ·))
    (h : xs ⊆ ys) : xs.Sublist ys := by
  induction ys generalizing xs with
  | nil => simp_all
  | cons b ys ih =>
    obtain ⟨z,t⟩ := List.pairwise_cons.mp v
    cases xs with
    | nil => simp
    | cons a xs =>
      obtain ⟨k,f⟩ := List.pairwise_cons.mp u
      obtain ⟨g,j⟩ := List.cons_subset.mp h
      have ba : b ≤ a := by
        rcases List.mem_cons.mp g with rfl | r
        · exact Nat.le_refl _
        · exact Nat.le_of_lt (z a r)
      have m : xs ⊆ ys := by
        intro i y
        rcases List.mem_cons.mp (j y) with rfl|w
        · exact (Nat.not_lt.mpr ba (k _ y)).elim
        · exact w
      by_cases e : a = b
      · subst a; exact List.Sublist.cons₂ _ (ih f t m)
      · exact List.Sublist.cons _ (ih (List.pairwise_cons.mpr ⟨k,f⟩) t
          (List.cons_subset.mpr ⟨(List.mem_cons.mp g).resolve_left e,m⟩))

theorem sorted (s : Text) : (cuts s).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

theorem positive (s : Text) (i : Nat) (h : i ∈ cuts s) : 0 < i := by
  have k := nonempty _ ((cut_iff ..).mp h).2.1
  cases i with
  | zero => exact (k rfl).elim
  | succ i => exact Nat.zero_lt_succ i

def plans (s : Text) := if accepts s then choose (cuts s) else []

def count (s : Text) : Nat := if accepts s then 2 ^ (cuts s).length else 0

-- connects: Panini.Whole.StreamCutMiddle | Panini.Whole.LiquidReplay | complete | A sublist of the independently legal offsets gives exactly one complete division.
theorem complete (s : Text) (js : List Nat) : js ∈ plans s ↔ Good s 0 js := by
  rw [plans,List.mem_ite_nil_right,read,selected,ordered s 0 js (.inl rfl),List.drop_zero]
  refine and_congr_right fun _ => ?_
  rw [List.pairwise_cons]
  exact ⟨fun h => ⟨⟨fun i k => positive s i (h.subset k), (sorted s).sublist h⟩,h.subset⟩,
    fun ⟨⟨_,w⟩,k⟩ => inclusion w (sorted s) k⟩

theorem exact_count (s : Text) :
    (plans s).Nodup ∧ (plans s).length = count s ∧
    ∀ js, js ∈ plans s ↔ ∀ v ∈ pieces s 0 js, ∃ x, String.mk v ∈ Liquid.run x := by
  refine ⟨?_,?_,complete s⟩
  · unfold plans
    split
    · exact no_duplicates _ (List.nodup_range.filter _)
    · simp
  · simp [plans,count,size,apply_ite List.length]

end Panini.Whole.StreamCut
