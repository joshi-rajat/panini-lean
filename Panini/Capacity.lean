import Panini.Inheritance

/-!
# Parallel reading as a finite scheduling problem

Imagine a reading pass with one equal unit of work for each of the 3983
rows. Each row requires its strict numerical sources in earlier rounds.
There are no other precedence constraints. A round has a fixed number of
lanes and each lane can hold one row. The model does not estimate the
time or effort needed for grammatical analysis or Lean development.
-/

namespace Panini.Capacity
open Scope ScopeData Inheritance

structure Schedule where
  time : Nat → Nat
  lane : Nat → Nat

structure Fits (s : Schedule) (width rounds : Nat) : Prop where
  bounds : ∀ i, i < 3983 → s.time i < rounds ∧ s.lane i < width
  separate : ∀ i, i < 3983 → ∀ j, j < 3983 → s.time i = s.time j → s.lane i = s.lane j → i = j
  order : ∀ i, i < 3983 → ∀ j ∈ sources i (table i), s.time j < s.time i

def Possible (width rounds : Nat) : Prop := ∃ s, Fits s width rounds

theorem enlarge {w t w' t' : Nat} (h : Possible w t) (hw : w ≤ w') (ht : t ≤ t') :
    Possible w' t' := by
  obtain ⟨s,hs⟩ := h
  exact ⟨s, fun i hi => ⟨Nat.lt_of_lt_of_le (hs.bounds i hi).1 ht,
    Nat.lt_of_lt_of_le (hs.bounds i hi).2 hw⟩, hs.separate, hs.order⟩

private theorem injects (f : Nat → Nat) (dom box : List Nat) (nd : dom.Nodup)
    (into : ∀ i ∈ dom, f i ∈ box)
    (inj : ∀ i ∈ dom, ∀ j ∈ dom, f i = f j → i = j) :
    dom.length ≤ box.length := by
  induction dom generalizing box with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have hx := into x List.mem_cons_self
    obtain ⟨fresh, good⟩ := List.nodup_cons.mp nd
    have hs : xs.length ≤ (box.erase (f x)).length := by
      apply ih _ good
      · intro i hi
        have hne : f i ≠ f x := by
          intro he
          exact fresh ((inj i (by simp [hi]) x (by simp) he) ▸ hi)
        exact (List.mem_erase_of_ne hne).mpr (into i (by simp [hi]))
      · exact fun i hi j hj => inj i (by simp [hi]) j (by simp [hj])
    rw [List.length_erase_of_mem hx] at hs
    have pos : 0 < box.length := List.length_pos_of_mem hx
    rw [List.length_cons]
    omega

theorem space (n : Nat) (f : Nat → Nat) (h : ∀ i, i < 3983 → f i < n)
    (inj : ∀ i, i < 3983 → ∀ j, j < 3983 → f i = f j → i = j) : 3983 ≤ n := by
  have ht := injects f (List.range 3983) (List.range n) List.nodup_range
    (fun i hi => List.mem_range.mpr (h i (List.mem_range.mp hi)))
    (fun i hi j hj => inj i (List.mem_range.mp hi) j (List.mem_range.mp hj))
  simpa only [List.length_range] using ht

variable {s : Schedule} {w t : Nat}

theorem earliest (h : Fits s w t) {i k : Nat} (hc : Chain table i k) : k ≤ s.time i := by
  induction hc with
  | stop _ => exact Nat.zero_le _
  | step hi hj _ ih => exact Nat.lt_of_le_of_lt ih (h.order _ hi _ hj)

-- connects: Panini.Inheritance | Panini.Scope | precedence | A longest strict source chain forces 22 separate rounds regardless of the number of lanes.
theorem precedence (h : Possible w t) : 22 ≤ t := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨i, hi⟩ := exact_maximum.1
  have good : i < 3983 := by cases hi <;> assumption
  exact Nat.lt_of_le_of_lt (earliest hs hi) (hs.bounds i good).1

theorem twelve_bound (h : Possible 12 t) : 332 ≤ t := by
  obtain ⟨s,hs⟩ := h
  have ht := space (12 * t) (fun i => 12 * s.time i + s.lane i)
    (by intro i hi; dsimp only; have := hs.bounds i hi; omega)
    (by
      intro i hi j hj eq
      dsimp only at eq
      have bi := hs.bounds i hi
      have bj := hs.bounds j hj
      apply hs.separate i hi j hj <;> omega)
  omega

/-- Encode all rows that can finish in the first two rounds in 241 places. -/
def EarlyBound (f : Nat → Nat) : Prop :=
  (∀ i, i < 3983 → depth i < 2 → f i < 241) ∧
  ∀ i, i < 3983 → depth i < 2 → ∀ j, j < 3983 → depth j < 2 → f i = f j → i = j

def compress (s : Schedule) (f : Nat → Nat) (i : Nat) : Nat :=
  if depth i < 2 then f i else 241 + 187 * (s.time i - 2) + s.lane i

/-- With at most 187 lanes the remaining twenty rounds can accommodate
at most 3740 further entries, two short of the required 3742. -/
theorem width_bound {f : Nat → Nat} (hf : EarlyBound f) (h : Possible w 22) :
    188 ≤ w := by
  obtain ⟨s,hs⟩ := h
  by_cases wide : 188 ≤ w
  · exact wide
  have dep (i : Nat) (hi : i < 3983) : depth i ≤ s.time i :=
    earliest hs (attain certified hi)
  have ht := space 3981 (compress s f) (by
    intro i hi
    have := hs.bounds i hi
    unfold compress
    split
    · rename_i hlow
      exact Nat.lt_trans (hf.1 i hi hlow) (by decide)
    · omega) (by
      intro i hi j hj eq
      have ib := hs.bounds i hi
      have jb := hs.bounds j hj
      have iL := dep i hi
      have jL := dep j hj
      unfold compress at eq
      split at eq <;> split at eq
      · exact hf.2 i hi (by assumption) j hj (by assumption) eq
      · have := hf.1 i hi (by assumption)
        omega
      · have := hf.1 j hj (by assumption)
        omega
      · apply hs.separate i hi j hj <;> omega)
  omega

end Panini.Capacity
