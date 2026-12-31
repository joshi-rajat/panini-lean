import Panini.Whole.IkChainDistinct

/-!
# A sharp bound on the size of the exhaustive search

For n positive vowel positions, at most (n−1)! completed schedules.
Equality for any nonempty sequence built only from i and ī. The last
result follows by closure under all choices of contraction site.
-/

namespace Panini.Whole.IkChain
open Batch B126 TimedIk
open Line (factorial)

theorem total_le {α β : Type} (xs : List α) (f : α → List β) (k : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ k) : (xs.flatMap f).length ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih fun y hy => h y (List.mem_cons_of_mem _ hy)) (h x List.mem_cons_self)

theorem positive (n : Nat) : 1 ≤ factorial n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [factorial,Nat.succ_mul]
    omega

-- connects: Panini.Whole.IkChainDistinct | Panini.Whole.LineFactorial | upper | The exact drop in vowel count bounds the number of distinct maximal histories across all scheduling choices.
theorem upper (w : Form) : (search w).length ≤ factorial (vowels w - 1) := by
  induction w using termination.induction with
  | h w ih =>
    by_cases k : choices w = []
    · rw [search,if_pos k]
      exact positive _
    have pos := List.length_pos_iff.mpr k
    have b := count_bound w
    have eq : vowels w - 1 = (vowels w - 2) + 1 := by omega
    rw [unfold_run k,eq,factorial]
    apply Nat.le_trans (total_le _ _ (factorial (vowels w - 2)) ?_)
    · exact Nat.mul_le_mul_right _ (by omega)
    intro m e
    have a := (step_iff ..).mp e
    have d := decrease a
    rw [List.length_map,← show vowels m.target - 1 = vowels w - 2 by omega]
    exact ih _ ⟨_,a,rfl⟩

def OnlyI (w : Form) := ∀ x ∈ w, x = .p .i ∨ x = .ii

theorem live (a b : Phone) (h : a = .p .i ∨ a = .ii) (k : b = .p .i ∨ b = .ii) :
    offer? a b = some ⟨.y,.length,[.ii]⟩ := by
  rcases h with rfl|rfl <;> rcases k with rfl|rfl <;> decide +kernel

theorem all_sites {w : Form} (h : OnlyI w) : (choices w).length = w.length - 1 := by
  induction w with
  | nil => simp [choices,sites]
  | cons a rest ih =>
    cases rest with
    | nil => simp [choices,sites]
    | cons b w =>
      have k := ih (fun x m => h x (List.mem_cons_of_mem _ m))
      rw [size_step,live a b (h a (by simp)) (h b (by simp)),k]
      simp

theorem closed {w : Form} {m : Move} (e : Step w m) (h : OnlyI w) :
    OnlyI m.target ∧ m.target.length + 1 = w.length := by
  rcases m with ⟨⟨l,a,b,r⟩,k⟩
  change w = l ++ a :: b :: r ∧ Proposal a b k at e
  obtain ⟨rfl,g⟩ := e
  have id := Option.some.inj (((offer_iff ..).mpr g).symm.trans
    (live a b (h a (by simp)) (h b (by simp))))
  subst k
  simp only [Move.target]
  constructor
  · intro x hx
    simp at hx
    rcases hx with u|u|u
    · exact h x (by simp [u])
    · exact .inr u
    · exact h x (by simp [u])
  · simp; omega

-- connects: Panini.Whole.LineFactorial | Panini.Whole.IkChainDistinct | maximal | An arbitrary string containing only i and ī realizes every branch of the factorial bound.
theorem maximal (w : Form) (h : OnlyI w) :
    (search w).length = factorial (w.length - 1) := by
  induction w using termination.induction with
  | h w ih =>
    have n := all_sites h
    by_cases k : choices w = []
    · rw [k,List.length_nil] at n
      rw [search,if_pos k,← n]
      rfl
    have p := List.length_pos_iff.mpr k
    have eq : w.length - 1 = (w.length - 2) + 1 := by omega
    rw [unfold_run k,Line.total_length _ _ (factorial (w.length - 2)),n,eq,factorial]
    intro m b
    have q := (step_iff ..).mp b
    obtain ⟨y,r⟩ := closed q h
    rw [List.length_map,ih _ ⟨_,q,rfl⟩ y,show m.target.length - 1 = w.length - 2 by omega]

theorem result_of_pair {w : Form} {m : Move} (e : Step w m) (h : OnlyI w)
    (one : m.target.length = 1) : m.target = [.ii] := by
  rcases m with ⟨⟨l,a,b,r⟩,k⟩
  change w = l ++ a :: b :: r ∧ Proposal a b k at e
  obtain ⟨rfl,g⟩ := e
  have id := Option.some.inj (((offer_iff ..).mpr g).symm.trans
    (live a b (h a (by simp)) (h b (by simp))))
  subst k
  simp [Move.target] at one ⊢
  have l0 : l = [] := List.length_eq_zero_iff.mp (by omega)
  have r0 : r = [] := List.length_eq_zero_iff.mp (by omega)
  simp [l0,r0]

theorem common_end {w ms u} (h : OnlyI w) (n : 2 ≤ w.length)
    (d : Derivation w ms u) : u = [.ii] := by
  induction d with
  | done f =>
    have t := all_sites h
    rw [(stopped _).mpr f] at t
    simp only [List.length_nil] at t
    omega
  | @more w m ms u e d ih =>
    obtain ⟨k,r⟩ := closed e h
    by_cases p : 2 ≤ m.target.length
    · exact ih k p
    · have len : m.target.length = 1 := by omega
      have t := all_sites k
      have f := (stopped m.target).mp (List.length_eq_zero_iff.mp (by omega))
      have a : u = m.target := by
        cases d with
        | done => rfl
        | more s _ => exact (f _ s).elim
      exact a.trans (result_of_pair e h len)

end Panini.Whole.IkChain
