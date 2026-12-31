import Panini.Whole.Segment

/-!
# Compute each suffix only once

At position i the table holds the list of all segmentations of the
suffix beginning at i. The last slot belongs to the empty suffix.
This shares work across prefixes. The number of actual segmentations
can still grow exponentially.
-/

namespace Panini.Whole.CompoundText
open Nested

abbrev Cuts := List (List Token)

def pull (s : List Char) (rest : List Cuts) (b : Bank) (v : Token) : Cuts :=
  if good (word b.lexicon v) = true ∧ 0 < v.stem.data.length ∧
      v.stem.data.isPrefixOf s = true then
    (rest[v.stem.data.length - 1]?.getD []).map (v :: ·)
  else []

def chart (b : Bank) : List Char → List Cuts
  | [] => [[[]]]
  | c :: cs =>
    let rest := chart b cs
    b.entries.flatMap (pull (c :: cs) rest b) :: rest

theorem chart_size (b : Bank) (s : List Char) : (chart b s).length = s.length + 1 := by
  induction s with
  | nil => rfl
  | cons _ _ h => simp [chart,h]

theorem entry (b : Bank) (s : List Char) (i : Nat) (h : i ≤ s.length) :
    (chart b s)[i]? = some (segments b (s.drop i)) := by
  induction s generalizing i with
  | nil =>
    have : i = 0 := Nat.eq_zero_of_le_zero h
    subst i
    rw [List.drop_zero,segments]
    rfl
  | cons c cs ih =>
    cases i with
    | succ i =>
      rw [List.drop_succ_cons,chart,List.getElem?_cons_succ]
      exact ih i (Nat.le_of_succ_le_succ h)
    | zero =>
      rw [chart,List.getElem?_cons_zero,List.drop_zero,segments,dif_neg (List.cons_ne_nil c cs)]
      apply congrArg some
      rw [List.flatMap_def,List.flatMap_def]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro v _
      unfold pull
      split
      · rename_i k
        have e := (List.isPrefixOf_iff_prefix.mp k.2.2).length_le
        rw [List.length_cons] at e
        have z := k.2.1
        rw [ih _ (by omega)]
        have d : (c :: cs).drop v.stem.data.length = cs.drop (v.stem.data.length - 1) := by
          cases j : v.stem.data.length with
          | zero => omega
          | succ n => rfl
        rw [d]
        rfl
      · rfl

def divide (b : Bank) (s : List Char) := (chart b s)[0]?.getD []

theorem divide_eq (b : Bank) (s : List Char) : divide b s = segments b s := by
  rw [divide,entry _ _ _ (Nat.zero_le _),List.drop_zero]
  rfl

theorem divide_iff (b : Bank) (s : List Char) (ts : List Token) :
    ts ∈ divide b s ↔ Known b ts ∧ Vocabulary b.lexicon ts ∧ letters ts = s := by
  rw [divide_eq,segments_iff]

end Panini.Whole.CompoundText
