import Panini.Whole.KharRank

/-!
# Winning means outranking every applicable alternative
-/

namespace Panini.Whole.Khar

def tie : Rule → Nat
  | .cluster => 0
  | .hiss => 1
  | .breath => 2
  | .dental => 3

def Earlier (p : Rank) (r t : Rule) :=
  p r < p t ∨ (p r = p t ∧ tie r ≤ tie t)

theorem trans {p r t u} (a : Earlier p r t) (b : Earlier p t u) : Earlier p r u := by
  unfold Earlier at *
  omega

theorem antisymm {p r t} (a : Earlier p r t) (b : Earlier p t r) : r = t := by
  unfold Earlier at *
  have e : tie r = tie t := by omega
  cases r <;> cases t <;> simp_all [tie]

def Best (p : Rank) (i : Window) (rs : List Rule) (b : Bid) :=
  b.1 ∈ rs ∧ b.2 = table i b.1 ∧
    ∀ r ∈ rs, table i r ≠ [] → b.2 ≠ [] ∧ Earlier p b.1 r

theorem start (p : Rank) (i : Window) (r : Rule) :
    Best p i [r] (r,table i r) := by
  simp [Best,Earlier]

theorem step {p i rs b r} (a : Best p i rs b)
    (t : ∀ q ∈ rs, tie r < tie q) :
    Best p i (r::rs) (prefer p b (r,table i r)) := by
  obtain ⟨mem,eq,j⟩ := a
  have u := t b.1 mem
  simp only [prefer,List.isEmpty_iff,Bool.or_eq_true,decide_eq_true_eq]
  split
  · rename_i no
    refine ⟨List.mem_cons_of_mem _ mem,eq,?_⟩
    intro z h k
    rcases List.mem_cons.mp h with rfl | m
    · contradiction
    · exact j z m k
  · rename_i ne
    split
    · rename_i pick
      refine ⟨List.mem_cons_self,rfl,?_⟩
      intro z h k
      refine ⟨ne,?_⟩
      rcases List.mem_cons.mp h with rfl | m
      · exact .inr ⟨rfl,Nat.le_refl _⟩
      · obtain ⟨l,g⟩ := j z m k
        have f := pick.resolve_left l
        exact trans (show Earlier p r b.1 by unfold Earlier; omega) g
    · rename_i stay
      have q := not_or.mp stay
      refine ⟨List.mem_cons_of_mem _ mem,eq,?_⟩
      intro z h k
      rcases List.mem_cons.mp h with rfl | m
      · exact ⟨q.1,.inl (Nat.lt_of_not_ge q.2)⟩
      · exact j z m k

theorem best (p : Rank) (i : Window) :
    Best p i [.cluster,.hiss,.breath,.dental] (resolve p i) := by
  have b := step (r := .breath) (start p i .dental) (by decide)
  have h := step (r := .hiss) b (by decide)
  exact step (r := .cluster) h (by decide)


def Wins (p : Rank) (i : Window) (r : Rule) (m : Mark) :=
  Offered i.cls i.cluster m r ∧
    ∀ t n, Offered i.cls i.cluster n t → Earlier p r t

theorem maximal (p : Rank) (i : Window) (r : Rule) (m : Mark) :
    (resolve p i).1 = r ∧ m ∈ (resolve p i).2 ↔ Wins p i r m := by
  obtain ⟨_,e,k⟩ := best p i
  have higher (t : Rule) (n : Mark) (h : Offered i.cls i.cluster n t) :=
    k t (by cases t <;> decide) (List.ne_nil_of_mem ((table_iff ..).mpr h))
  rw [e,table_iff]
  constructor
  · rintro ⟨rfl,j⟩
    exact ⟨j,fun t n v => (higher t n v).2⟩
  · rintro ⟨j,g⟩
    obtain ⟨v,l⟩ := higher r m j
    obtain ⟨n,h⟩ := List.exists_mem_of_ne_nil _ v
    rw [e,table_iff] at h
    obtain rfl := antisymm l (g _ _ h)
    exact ⟨rfl,j⟩

end Panini.Whole.Khar
