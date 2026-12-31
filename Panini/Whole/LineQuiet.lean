import Panini.Whole.LineSilent

/-!
# A sharp upper bound on consecutive invisible steps at the start

Before contact the last word ends in s. Every permitted output
ends in visarga at pause. Accordingly a nonempty initial line
cannot be finished by a sequence of invisible steps alone.
-/

namespace Panini.Whole.Line

inductive Quiet : State → Nat → State → Prop
  | nil (s : State) : Quiet s 0 s
  | step {s t u : State} {i n : Nat} :
      t ∈ edit s i → display t = display s → Quiet t n u → Quiet s (n+1) u

theorem accounting {s u n} (q : Quiet s n u) :
    n + (pending u).length = (pending s).length ∧ display u = display s ∧ texts u ⊆ texts s := by
  induction q with
  | nil => simp
  | step h e _ ih =>
    have k := decreases h
    exact ⟨by omega,ih.2.1.trans e,List.Subset.trans ih.2.2 (step h)⟩

theorem final_letter (xs : List Entry) (h : xs ≠ []) :
    (display (initial xs)).data.getLast? = some 's' ∧
    ∀ w ∈ texts (initial xs), w.data.getLast? = some 'ḥ' := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    change (display (⟨x,none⟩ :: initial xs)).data.getLast? = _ ∧
      ∀ w ∈ texts (⟨x,none⟩ :: initial xs), _
    cases xs with
    | nil =>
      constructor
      · change ((x.stem.body ++ "as") ++ "").data.getLast? = _
        rw [String.append_empty,String.data_append,List.getLast?_append]; rfl
      · intro w k
        have e : w = x.stem.body ++ "aḥ" ++ "" := List.mem_singleton.mp k
        rw [e,String.append_empty,String.data_append,List.getLast?_append]; rfl
    | cons y ys =>
      obtain ⟨first,last⟩ := ih (by simp)
      constructor
      · rw [display,String.data_append,List.getLast?_append,first]; rfl
      · intro w k
        obtain ⟨_,_,v,m,rfl⟩ := (head ..).mp k
        rw [String.data_append,List.getLast?_append,last v m]; rfl

theorem limit {xs : List Entry} {u : State} {n : Nat} (q : Quiet (initial xs) n u) :
    n ≤ xs.length - 1 := by
  obtain ⟨l,e,m⟩ := accounting q
  rw [numbered,List.length_range] at l
  by_cases k : xs = []
  · subst xs; simp at l; omega
  have z : pending u ≠ [] := by
    intro j
    rw [finish _ j] at m
    obtain ⟨a,b⟩ := final_letter xs k
    have f := b _ (m List.mem_cons_self)
    rw [e,a] at f
    contradiction
  have p := mt List.length_eq_zero_iff.mp z
  omega

end Panini.Whole.Line
