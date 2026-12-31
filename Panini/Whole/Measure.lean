import Std

/-!
# Detecting the first uncovered unit of a measure

Work with half-open integer intervals. The end of one segment may be
the beginning of the next. Empty or backwards segments cover nothing.
Neither expansion into individual units nor a bound on the axis is
needed to compute the first gap.
-/

namespace Panini.Whole.Measure

structure Segment where
  start : Nat
  stop : Nat
  deriving Repr, DecidableEq

def Inside (x : Segment) (u : Nat) := x.start ≤ u ∧ u < x.stop

def Covered (xs : List Segment) (u : Nat) :=
  ∃ x ∈ xs, Inside x u

def ordered (a b : Segment) := decide (a.start ≤ b.start)

/-- Each recursive step removes the leftmost remaining segment,
including when the segment fails to advance the current point. -/
def walk (a : Nat) : List Segment → Nat
  | [] => a
  | x :: xs => if x.start ≤ a then walk (max a x.stop) xs else a

def First (xs : List Segment) (a g : Nat) :=
  a ≤ g ∧ ¬Covered xs g ∧ ∀ u, a ≤ u → u < g → Covered xs u

theorem sorted (xs : List Segment) :
    (xs.mergeSort ordered).Pairwise (fun x y => x.start ≤ y.start) := by
  have p : ∀ a b c, ordered a b = true → ordered b c = true → ordered a c = true := by
    simp only [ordered,decide_eq_true_eq]
    exact fun _ _ _ => Nat.le_trans
  have q : ∀ a b, (ordered a b || ordered b a) = true := by
    simp only [ordered,Bool.or_eq_true,decide_eq_true_eq]
    exact fun _ _ => Nat.le_total _ _
  simpa only [ordered,decide_eq_true_eq] using List.sorted_mergeSort p q xs

theorem step (a : Nat) (xs : List Segment)
    (h : xs.Pairwise (fun x y => x.start ≤ y.start)) : First xs a (walk a xs) := by
  induction xs generalizing a with
  | nil => simp [First,walk,Covered]
  | cons x xs ih =>
    obtain ⟨l,s⟩ := List.pairwise_cons.mp h
    rw [walk]
    split
    · rename_i e
      obtain ⟨b,m,v⟩ := ih (max a x.stop) s
      refine ⟨by omega,?_,?_⟩
      · rintro ⟨y,i,_,t⟩
        rcases List.mem_cons.mp i with rfl|j
        · omega
        · exact m ⟨y,j,by assumption,t⟩
      · intro u k r
        by_cases p : u < x.stop
        · exact ⟨x,List.mem_cons_self,by omega,p⟩
        · obtain ⟨y,j,f⟩ := v u (by omega) r
          exact ⟨y,List.mem_cons_of_mem _ j,f⟩
    · rename_i e
      refine ⟨Nat.le_refl _,?_,by intros; omega⟩
      rintro ⟨y,i,p,_⟩
      rcases List.mem_cons.mp i with rfl|j
      · exact e p
      · exact e (Nat.le_trans (l _ j) p)

def gap (xs : List Segment) (a : Nat) := walk a (xs.mergeSort ordered)

theorem earliest (xs : List Segment) (a : Nat) : First xs a (gap xs a) := by
  simpa only [gap,First,Covered,List.mem_mergeSort] using step a _ (sorted xs)

theorem unique {xs : List Segment} {a u : Nat} (p : First xs a u) : gap xs a = u := by
  obtain ⟨h,e,j⟩ := earliest xs a
  obtain ⟨k,m,r⟩ := p
  exact Nat.le_antisymm (Nat.le_of_not_gt fun i => m (j u k i))
    (Nat.le_of_not_gt fun i => e (r _ h i))

def Throughout (xs : List Segment) (a b : Nat) :=
  ∀ u, a ≤ u → u < b → Covered xs u

theorem throughout_iff (xs : List Segment) (a b : Nat) :
    b ≤ gap xs a ↔ Throughout xs a b := by
  obtain ⟨h,e,j⟩ := earliest xs a
  exact ⟨fun p u k t => j u k (by omega),fun r => Nat.le_of_not_gt fun i => e (r _ h i)⟩

end Panini.Whole.Measure
