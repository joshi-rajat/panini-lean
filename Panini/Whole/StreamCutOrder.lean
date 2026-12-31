import Panini.Whole.StreamCutMiddle

/-!
# Independent decisions to split or merge

Use character offsets, counted from zero. Test each cut once against
the original whole text. A legal division must put a genuine output
of the forward grammar in every interval, including both ends.
-/

namespace Panini.Whole.StreamCut

def cuts (s : Text) :=
  (List.range s.length).filter fun i => accepts (s.take i) && accepts (s.drop i)

theorem cut_iff (s : Text) (i : Nat) :
    i ∈ cuts s ↔ i < s.length ∧ Licensed (s.take i) ∧ Licensed (s.drop i) := by
  simp [cuts,read]

def sectionAt (s : Text) (i j : Nat) := (s.take j).drop i

def pieces (s : Text) : Nat → List Nat → List Text
  | i,[] => [s.drop i]
  | i,j::js => sectionAt s i j :: pieces s j js

def Good (s : Text) (i : Nat) (js : List Nat) :=
  ∀ v ∈ pieces s i js, Licensed v

theorem step (s : Text) (i j : Nat) (js : List Nat) :
    Good s i (j::js) ↔ Licensed (sectionAt s i j) ∧ Good s j js := by
  simp only [Good,pieces,List.forall_mem_cons]

theorem last (s : Text) (i : Nat) : Good s i [] ↔ Licensed (s.drop i) := by
  simp [Good,pieces]

theorem before {s : Text} {i j : Nat} (k : i ≤ j) :
    s.take i ++ sectionAt s i j = s.take j := by
  have h := List.take_append_drop i (s.take j)
  rwa [List.take_take,Nat.min_eq_left k] at h

theorem after {s : Text} {i j : Nat} (k : i ≤ j) :
    sectionAt s i j ++ s.drop j = s.drop i := by
  rw [sectionAt,List.drop_take]
  have a := List.take_append_drop (j-i) (s.drop i)
  rwa [List.drop_drop,Nat.add_sub_of_le k] at a

theorem later {s : Text} {i j : Nat} (h : Licensed (sectionAt s i j)) : i < j := by
  have v := nonempty _ h
  apply Classical.byContradiction
  intro k
  exact v (List.drop_eq_nil_of_le (by rw [List.length_take]; omega))

theorem last_pos {s : Text} {i : Nat} (k : Licensed (s.drop i)) : i < s.length := by
  apply Classical.byContradiction
  intro e
  exact nonempty _ k (List.drop_eq_nil_of_le (by omega))

theorem closed {s : Text} {i : Nat} {js : List Nat} (h : Good s i js) :
    Licensed (s.drop i) := by
  induction js generalizing i with
  | nil => exact (last ..).mp h
  | cons j js ih =>
    obtain ⟨a,b⟩ := (step ..).mp h
    rw [← after (Nat.le_of_lt (later a))]
    exact append a (ih b)

theorem ordered (s : Text) (i : Nat) (js : List Nat)
    (prev : i = 0 ∨ Licensed (s.take i)) :
    Good s i js ↔ Licensed (s.drop i) ∧ (i::js).Pairwise (· < ·) ∧ js ⊆ cuts s := by
  induction js generalizing i with
  | nil => simp [last]
  | cons j js ih =>
    rw [step]
    constructor
    · rintro ⟨a,b⟩
      have u := later a
      have t : Licensed (s.take j) := by
        rcases prev with rfl|q
        · simpa [sectionAt] using a
        · rw [← before (Nat.le_of_lt u)]
          exact append q a
      obtain ⟨d,w,f⟩ := (ih j (.inr t)).mp b
      refine ⟨closed ((step ..).mpr ⟨a,b⟩),List.pairwise_cons.mpr ⟨?_,w⟩,
        List.cons_subset.mpr ⟨(cut_iff ..).mpr ⟨last_pos d,t,d⟩,f⟩⟩
      rw [List.forall_mem_cons]
      exact ⟨u,fun l e => Nat.lt_trans u ((List.pairwise_cons.mp w).1 l e)⟩
    · rintro ⟨d,w,f⟩
      obtain ⟨v,k⟩ := List.cons_subset.mp f
      obtain ⟨z,a,b⟩ := (cut_iff ..).mp v
      obtain ⟨m,t⟩ := List.pairwise_cons.mp w
      have u : i < j := m j (by simp)
      refine ⟨?_,(ih j (.inr a)).mpr ⟨b,t,k⟩⟩
      have ne : sectionAt s i j ≠ [] := by
        intro e
        have r := congrArg List.length e
        simp [sectionAt] at r
        omega
      exact middle (x := s.take i) (z := s.drop j) (by rwa [before (Nat.le_of_lt u)])
        (by rwa [after (Nat.le_of_lt u)]) ne

end Panini.Whole.StreamCut
