import Panini.Whole.StreamCutMerge

/-!
# The unique finest division

A legal division with no internally divisible piece has to use
every legal boundary. The proof uses the extension and overlap laws
of this language. In a general grammar a split can prevent another.
-/

namespace Panini.Whole.StreamCut

theorem between {s : Text} {i j : Nat} (lt : i < j) (bound : j ≤ s.length)
    (a : Licensed (s.drop i)) (b : Licensed (s.take j)) :
    Licensed (sectionAt s i j) := by
  have u := Nat.le_of_lt lt
  apply middle (x := s.take i) (z := s.drop j) (by rwa [before u]) (by rwa [after u])
  intro h
  have k := congrArg List.length h
  simp [sectionAt] at k
  omega

theorem split_at (s : Text) {i j k : Nat} (u : i ≤ k) (v : k ≤ j) :
    sectionAt s i j = sectionAt s i k ++ sectionAt s k j := by
  have h := after (s := s.take j) (i := i) (j := k) u
  unfold sectionAt at *
  rw [List.take_take,Nat.min_eq_left v] at h
  exact h.symm

theorem needed (s : Text) (i : Nat) (js : List Nat) (a : Good s i js)
    (d : ∀ v ∈ pieces s i js, Atomic v) :
    ∀ k ∈ cuts s, i < k → k ∈ js := by
  induction js generalizing i with
  | nil =>
    intro k m f
    obtain ⟨u,h,t⟩ := (cut_iff ..).mp m
    have n := d (s.drop i) List.mem_cons_self
    exact (n _ _ (after (Nat.le_of_lt f)).symm
      (between f (Nat.le_of_lt u) (closed a) h) t).elim
  | cons j js ih =>
    intro k m f
    obtain ⟨u,h,t⟩ := (cut_iff ..).mp m
    rw [pieces,List.forall_mem_cons] at d
    obtain ⟨q,r⟩ := (step ..).mp a
    rcases Nat.lt_trichotomy k j with v|v|v
    · have l : Licensed (sectionAt s i k) := between f (Nat.le_of_lt u)
        (closed ((step ..).mpr ⟨q,r⟩)) h
      have z : Licensed (sectionAt s k j) := by
        have ne : sectionAt s k j ≠ [] := by
          have b := last_pos (closed r)
          intro e
          have p := congrArg List.length e
          simp [sectionAt] at p
          omega
        exact middle (x := sectionAt s i k) (z := s.drop j)
          (by rwa [← split_at s (Nat.le_of_lt f) (Nat.le_of_lt v)])
          (by rwa [after (Nat.le_of_lt v)]) ne
      exact (d.1 _ _ (split_at s (Nat.le_of_lt f) (Nat.le_of_lt v)) l z).elim
    · exact List.mem_cons.mpr (.inl v)
    · exact List.mem_cons_of_mem _ (ih j r d.2 k m v)

theorem finest (s : Text) (js : List Nat) (a : Good s 0 js)
    (d : ∀ v ∈ pieces s 0 js, Atomic v) : js = cuts s := by
  obtain ⟨_,p,f⟩ := (ordered s 0 js (.inl rfl)).mp a
  have b := (List.pairwise_cons.mp p).2
  have u := inclusion b (sorted s) f
  have v := inclusion (sorted s) b (fun k m => needed s 0 js a d k m (positive s k m))
  exact u.eq_of_length_le v.length_le

end Panini.Whole.StreamCut
