import Panini.Whole.VipsaInverse

/-!
# A family of test strings with many different cuts

Use the open spelling interface. These are synthetic stems, not
dictionary entries. Each +1 in the index adds one go to the base
of the subject, consuming two go from the predicate.
-/

namespace Panini.Whole.Vipsa.Grid
open Batch Integration Nominal

def blocks : Nat → String
  | 0 => ""
  | n+1 => "go" ++ blocks n

theorem plus (n m : Nat) : blocks n ++ blocks m = blocks (n+m) := by
  induction n with
  | zero => simp [blocks]
  | succ n ih => rw [Nat.succ_add,blocks,blocks,String.append_assoc,ih]

theorem add (n : Nat) : blocks (n+1) = blocks n ++ "go" := by
  rw [← plus]
  rfl

def base (n : Nat) := blocks n ++ "g"
def stem (n : Nat) := base n ++ "a"

theorem spells (n : Nat) : ∃ xs, Nasal.spell xs = stem n := by
  induction n with
  | zero => exact ⟨[.listed .g,.listed .a],rfl⟩
  | succ n ih =>
    obtain ⟨xs,h⟩ := ih
    refine ⟨[.listed .g,.listed .o] ++ xs,?_⟩
    rw [Grammar.Phonemes.spell_append,h]
    simp only [stem,base,blocks,String.append_assoc]
    rfl

theorem shape (n : Nat) :
    (blocks n).data.length = 2*n ∧ ∀ c ∈ (blocks n).data, c ∈ Retroflex.alphabet := by
  induction n with
  | zero => simp [blocks]
  | succ n ih =>
    rw [blocks,String.data_append,show "go".data = ['g','o'] from rfl]
    simp only [List.length_append,List.length_cons,List.length_nil,ih.1]
    refine ⟨by omega,fun c j => ?_⟩
    rcases List.mem_append.mp j with h|h
    · exact (by decide : ∀ x ∈ ['g','o'], x ∈ Retroflex.alphabet) c h
    · exact ih.2 c h

theorem accepted (n : Nat) : BaseOf (stem n) (base n) := by
  refine ⟨String.data_append ..,?_,?_⟩
  · simp [base,String.data_append]
  · intro c j
    rw [base,String.data_append] at j
    rcases List.mem_append.mp j with h|h
    · exact (shape n).2 c h
    · exact (by decide : ∀ x ∈ ['g'], x ∈ Retroflex.alphabet) c h

theorem soft (n : Nat) : Near.Soft (stem n) := by
  cases n <;> rfl

theorem different {n m : Nat} (a : stem n = stem m) : n = m := by
  have j := congrArg (fun s => s.data.length) a
  simp only [stem,base,String.data_append,List.length_append,(shape n).1,(shape m).1] at j
  omega

end Panini.Whole.Vipsa.Grid
