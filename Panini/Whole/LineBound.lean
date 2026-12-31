import Panini.Whole.LineCount

/-!
# Predict exact counts directly from the initial stems

The first stem has no left neighbor. Every later one can contribute
one binary choice. The rightmost word itself ends at pause.
-/

namespace Panini.Whole.Line
open Approach Integration

def varies (x : Entry) :=
  !cluster x.stem &&
    [Khar.Class.hiss,.back,.lip].contains (Khar.group x.stem.first)

theorem varies_iff (x : Entry) : varies x = true ↔ (table x.stem).length = 2 := by
  simp only [multiple,varies,Bool.and_eq_true,Bool.not_eq_true',List.contains_iff_mem]

def contacts (xs : List Entry) := xs.tail.countP varies

theorem choices (xs : List Entry) : bits (initial xs) = contacts xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change bits (⟨x,none⟩ :: initial xs) = _
    rw [bits,ih]
    cases xs with
    | nil => rfl
    | cons y ys =>
      change (if (table y.stem).length = 2 then ys.countP varies + 1 else ys.countP varies) =
        (y :: ys).countP varies
      by_cases h : varies y = true <;> simp [List.countP_cons,← varies_iff,h]

theorem line_counts (xs : List Entry) :
    (texts (initial xs)).Nodup ∧
    (texts (initial xs)).length = 2 ^ contacts xs ∧
    (Engine.runs system (initial xs)).length = 2 ^ contacts xs * factorial xs.length := by
  rw [binary,total,choices,numbered,List.length_range]
  exact ⟨distinct _,rfl,rfl⟩

theorem bound (xs : List Entry) :
    (texts (initial xs)).length ≤ 2 ^ (xs.length - 1) := by
  rw [(line_counts xs).2.1,contacts,← List.length_tail]
  exact Nat.pow_le_pow_right (by decide) List.countP_le_length

def sample : Entry := ⟨⟨.p .k,[.p .a,.p .l]⟩,Or.inl rfl⟩

theorem sharp (n : Nat) :
    (texts (initial (List.replicate n sample))).length = 2 ^ (n-1) := by
  rw [(line_counts _).2.1,contacts,List.tail_replicate,List.countP_replicate,if_pos (by rfl)]

end Panini.Whole.Line
