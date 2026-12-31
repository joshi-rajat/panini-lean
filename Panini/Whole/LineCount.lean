import Panini.Whole.LineFactorial

/-!
# All orders versus all outputs

Partition the actual list of engine outcomes by spelling. In a
partially settled line each open site with two possible endings
contributes one binary choice. A closed site contributes none.
-/

namespace Panini.Whole.Line
open Integration Approach

private theorem divide (xs : List State) (w : String) :
    xs.length = (xs.filter fun t => display t == w).length +
      (xs.filter fun t => display t != w).length := by
  induction xs with
  | nil => rfl
  | cons u xs ih =>
    by_cases h : display u = w <;> simp [h] <;> omega

private theorem partition (xs : List State) (ws : List String) (k : Nat) (h : ws.Nodup)
    (all : ∀ t ∈ xs, display t ∈ ws)
    (u : ∀ w ∈ ws, (xs.filter fun t => display t == w).length = k) :
    xs.length = ws.length * k := by
  induction ws generalizing xs with
  | nil =>
    have e : xs = [] := by
      apply Classical.byContradiction
      intro j
      obtain ⟨t,m⟩ := List.exists_mem_of_ne_nil _ j
      exact List.not_mem_nil (all _ m)
    simp [e]
  | cons w ws ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp h
    rw [divide xs w,u w List.mem_cons_self,List.length_cons,Nat.succ_mul,Nat.add_comm]
    apply congrArg (· + k)
    apply ih _ d
    · intro t m
      obtain ⟨a,b⟩ := List.mem_filter.mp m
      exact (List.mem_cons.mp (all t a)).resolve_left (bne_iff_ne.mp b)
    · intro v a
      have ne : v ≠ w := by rintro rfl; contradiction
      rw [List.filter_filter,← u v (List.mem_cons_of_mem w a)]
      apply congrArg List.length
      apply List.filter_congr
      intro t _
      by_cases p : display t = v <;> simp [p,ne]

def bits : State → Nat
  | [] => 0
  | c :: s => if (menu c s).length = 2 then bits s + 1 else bits s

theorem binary (s : State) : (texts s).length = 2 ^ bits s := by
  induction s with
  | nil => rfl
  | cons c s ih =>
    rw [texts,lengths,ih,bits]
    rcases one_two (choice c s) with h|h <;> simp [h,Nat.pow_succ,Nat.mul_comm]

theorem total (s : State) :
    (Engine.runs system s).length = 2 ^ bits s * factorial (pending s).length := by
  have k : (Engine.outcomes system s).length = (Engine.runs system s).length :=
    List.length_map _
  rw [← k,← binary]
  apply partition _ _ _ (distinct _)
  · intro t h
    obtain ⟨_,j⟩ := Engine.mem_outcomes.mp h
    exact (complete j).2
  · exact fun w h => multiplicity s w h

end Panini.Whole.Line
