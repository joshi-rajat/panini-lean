import Panini.Whole.LineWays

/-!
# Exact factorial multiplicity

With n positions left, every attainable spelling is produced by
exactly n! branches of the exhaustive engine. Dropping all dead
children is justified independently for each possible next position.
-/

namespace Panini.Whole.Line
open Integration

def factorial : Nat → Nat
  | 0 => 1
  | k+1 => (k+1) * factorial k

theorem total_length {α β : Type} (xs : List α) (f : α → List β) (k : Nat)
    (h : ∀ x ∈ xs, (f x).length = k) :
    (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,h x List.mem_cons_self]
    rw [ih (fun t ht => h _ (List.mem_cons_of_mem _ ht)),Nat.succ_mul,Nat.add_comm]

theorem expand (s : State) (w : String) (h : pending s ≠ []) :
    ways s w = (pending s).flatMap (fun i => (edit s i).flatMap fun u => ways u w) := by
  have k : system.next s ≠ [] := mt (stop _).mp h
  simp only [ways,Engine.outcomes_eq system s,List.isEmpty_iff,k,if_false,
    List.filter_flatMap]
  change ((next s).flatMap _) = _
  simp only [next,List.flatMap_assoc,List.flatMap_map]

theorem multiplicity (s : State) (w : String) (h : w ∈ texts s) :
    (ways s w).length = factorial (pending s).length := by
  generalize hn : (pending s).length = n
  induction n generalizing s with
  | zero =>
    have p := List.length_eq_zero_iff.mp hn
    have e := (stop _).mpr p
    rw [finish _ p] at h
    have t : system.next s = [] := e
    rw [List.mem_singleton.mp h,ways,Engine.outcomes_eq,t]
    simp [factorial]
  | succ n ih =>
    have ne : pending s ≠ [] := by intro k; simp [k] at hn
    rw [expand s w ne,total_length _ _ (factorial n),hn,factorial]
    intro i hi
    obtain ⟨t,k,a⟩ := keep hi h
    have j := decreases k
    rw [branch k a]
    exact ih t a (by omega)

theorem per_word (xs : List Entry) (w : String) :
    (ways (initial xs) w).length =
    if w ∈ texts (initial xs) then factorial xs.length else 0 := by
  split
  · rename_i h
    rw [multiplicity _ _ h,numbered,List.length_range]
  · rename_i h
    have e : ways (initial xs) w = [] :=
      Classical.byContradiction fun k => h ((possible_text ..).mp k)
    rw [e]; rfl

end Panini.Whole.Line
