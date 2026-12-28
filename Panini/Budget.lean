import Panini.Intervals

/-!
# Joint lower bounds for sounds and markers

Each label in a distinguished roster costs at least one position beyond the
inventory. Either it occurs again in the sound list or it requires a marker
of its own. The hypotheses permit any number of additional copies, as well
as repeated or unused marker entries.
-/

namespace Panini

variable {α : Type _}

-- Erasing one copy of each chosen label still leaves every label in place.
private theorem length_le_of_extra_positions [DecidableEq α] {names xs ds : List α}
    (hn : names.Nodup) (cover : ∀ x ∈ names, x ∈ xs)
    (distinct : ds.Nodup) (extra : ∀ d ∈ ds, d ∈ xs.erase d) :
    names.length + ds.length ≤ xs.length := by
  induction ds generalizing xs with
  | nil => exact length_le_of_cover hn cover
  | cons a ds ih =>
    obtain ⟨fresh, unique⟩ := List.nodup_cons.mp distinct
    have remains := extra a List.mem_cons_self
    have present := List.mem_of_mem_erase remains
    have smaller : ∀ x ∈ names, x ∈ xs.erase a := by
      intro x hx
      by_cases eq : x = a
      · exact eq.symm ▸ remains
      · exact (List.mem_erase_of_ne eq).mpr (cover x hx)
    have others : ∀ d ∈ ds, d ∈ (xs.erase a).erase d := by
      intro d hd
      have ne : d ≠ a := fun e => fresh (e ▸ hd)
      rw [List.erase_comm, List.mem_erase_of_ne ne]
      exact extra d (List.mem_cons_of_mem a hd)
    have le := ih smaller unique others
    have pos := List.length_pos_of_mem present
    rw [List.length_erase_of_mem present] at le
    rw [List.length_cons]
    omega

/-- Each distinct label that repeats requires one extra position. -/
theorem length_le_of_repeats {names xs ds : List α}
    (hn : names.Nodup) (cover : ∀ x ∈ names, x ∈ xs)
    (distinct : ds.Nodup) (repeats : ∀ d ∈ ds, ¬ Single xs d) :
    names.length + ds.length ≤ xs.length := by
  classical
  exact length_le_of_extra_positions hn cover distinct
    (fun d hd => mem_erase_of_repeat (repeats d hd))

variable {names xs roster extra : List α} {marks : List Nat} {f : α → Nat}

/-- The labels in `extra` always repeat. For each roster entry, count
either its extra sound or a distinct marker assigned by `f`. -/
theorem budget
    (hn : names.Nodup) (cover : ∀ x ∈ names, x ∈ xs)
    (apart : (extra ++ roster).Nodup)
    (repeated : ∀ x ∈ extra, ¬ Single xs x)
    (paid : ∀ x ∈ roster, Single xs x → f x ∈ marks)
    (inj : ∀ x ∈ roster, ∀ y ∈ roster, Single xs x → Single xs y → f x = f y → x = y) :
    names.length + extra.length + roster.length ≤ xs.length + marks.length := by
  induction roster generalizing extra marks with
  | nil =>
    rw [List.append_nil] at apart
    exact Nat.le_trans (length_le_of_repeats hn cover apart repeated) (Nat.le_add_right _ _)
  | cons a rest ih =>
    have nextInj : ∀ x ∈ rest, ∀ y ∈ rest, Single xs x → Single xs y → f x = f y → x = y :=
      fun x hx y hy => inj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)
    by_cases sa : Single xs a
    · -- Reserve the marker assigned to a. No other single can use it.
      have unique := (List.sublist_append_right extra (a :: rest)).nodup apart
      have fresh := (List.nodup_cons.mp unique).1
      have nextPaid : ∀ x ∈ rest, Single xs x → f x ∈ marks.erase (f a) := by
        intro x hx sx
        have h := List.mem_cons_of_mem a hx
        have ne : f x ≠ f a := fun e =>
          fresh (inj x h a List.mem_cons_self sx sa e ▸ hx)
        exact (List.mem_erase_of_ne ne).mpr (paid x h sx)
      have sub : rest.Sublist (a :: rest) := .cons a (.refl _)
      have le := ih ((sub.append_left extra).nodup apart) repeated nextPaid nextInj
      have present := paid a List.mem_cons_self sa
      have pos := List.length_pos_of_mem present
      rw [List.length_erase_of_mem present] at le
      rw [List.length_cons]
      omega
    · -- Shift a from the roster to the list of known repeats.
      have nextApart : (extra ++ [a] ++ rest).Nodup := by simpa using apart
      have nextRepeated : ∀ x ∈ extra ++ [a], ¬ Single xs x := by
        intro x hx
        rcases List.mem_append.mp hx with h | h
        · exact repeated x h
        · exact (List.mem_singleton.mp h).symm ▸ sa
      have nextPaid : ∀ x ∈ rest, Single xs x → f x ∈ marks :=
        fun x hx => paid x (List.mem_cons_of_mem a hx)
      have le := ih nextApart nextRepeated nextPaid nextInj
      simp only [List.length_append, List.length_cons, List.length_nil] at le ⊢
      omega

/-- If the representation also requires a marker outside the assigned
markers, reserve it before applying the general bound. -/
theorem budget_bonus
    (hn : names.Nodup) (cover : ∀ x ∈ names, x ∈ xs)
    (apart : (extra ++ roster).Nodup)
    (repeated : ∀ x ∈ extra, ¬ Single xs x)
    (paid : ∀ x ∈ roster, Single xs x → f x ∈ marks)
    (inj : ∀ x ∈ roster, ∀ y ∈ roster, Single xs x → Single xs y → f x = f y → x = y)
    {bonus : Nat} (bonusMem : bonus ∈ marks)
    (fresh : ∀ x ∈ roster, Single xs x → f x ≠ bonus) :
    names.length + extra.length + roster.length + 1 ≤ xs.length + marks.length := by
  have rest : ∀ x ∈ roster, Single xs x → f x ∈ marks.erase bonus :=
    fun x hx sx => (List.mem_erase_of_ne (fresh x hx sx)).mpr (paid x hx sx)
  have le := budget hn cover apart repeated rest inj
  have pos := List.length_pos_of_mem bonusMem
  rw [List.length_erase_of_mem bonusMem] at le
  omega

end Panini
