import Panini.Whole.DeclChart

/-!
# Counting segmentations with multiplicity

The suffix table stores one natural number per starting position. At each
cut, every local reading admits the same set of continuations. Multiplying
the two sizes counts all paths, including repeated labels and coincident
results from different cuts. The empty suffix contributes one path.

We count invocations of the local reader. This does not bound the cost of
forming substrings, indexing lists, doing arithmetic or running the reader.
-/

namespace Panini.Whole.DeclChartCount

variable {α : Type}
variable (scan : Bool → String → List α)

/-- One entry per candidate cut, obtained from one local scan. -/
private def widths (first : Bool) (c : Char) (cs : List Char) (rest : List Nat) : List Nat :=
  (List.range (cs.length + 1)).map fun i =>
    (scan first (String.mk (c :: cs.take i))).length * rest[i]?.getD 0

/-- The first component stores the suffix counts. Only the full input
uses the supplied flag. The second component tallies the cuts examined. -/
def run : Bool → List Char → List Nat × Nat
  | _, [] => ([1], 0)
  | first, c :: cs =>
    let rest := run false cs
    let w := widths scan first c cs rest.1
    (w.sum :: rest.1, w.length + rest.2)

def table (first : Bool) (cs : List Char) : List Nat := (run scan first cs).1

def count (first : Bool) (cs : List Char) : Nat := (table scan first cs).headD 0

theorem size (first : Bool) (cs : List Char) : (table scan first cs).length = cs.length + 1 := by
  unfold table
  induction cs generalizing first <;> simp_all [run]

/-- Exactly n(n+1)/2 calls in the counting pass on n characters. -/
theorem calls (first : Bool) (cs : List Char) :
    2 * (run scan first cs).2 = cs.length * (cs.length + 1) := by
  induction cs generalizing first with
  | nil => rfl
  | cons c cs ih =>
    simp only [run, widths, List.length_map, List.length_range, List.length_cons,
      Nat.mul_add 2, ih false]
    rw [Nat.mul_add (cs.length + 1), Nat.add_mul, Nat.one_mul, Nat.mul_one]
    omega

private theorem block_size (xs : List α) (ys : DeclChart.Columns α) :
    (xs.flatMap fun x => ys.map (x :: ·)).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
      Nat.succ_mul, Nat.add_comm]

private theorem slot_size (rest : List (DeclChart.Columns α)) (i : Nat) :
    ((rest.map List.length)[i]?.getD 0) = (rest[i]?.getD []).length := by
  rw [List.getElem?_map]
  cases rest[i]? <;> rfl

private theorem step_size (first : Bool) (c : Char) (cs : List Char)
    (rest : List (DeclChart.Columns α)) :
    (widths scan first c cs (rest.map List.length)).sum =
      (DeclChart.step scan first c cs rest).length := by
  unfold widths DeclChart.step
  rw [List.length_flatMap]
  simp only [block_size, slot_size]

theorem table_eq (cs : List Char) :
    table scan false cs = (DeclChart.chart scan cs).map List.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change (widths scan false c cs (table scan false cs)).sum :: table scan false cs = _
    rw [ih, step_size]
    rfl

theorem exact (first : Bool) (cs : List Char) :
    count scan first cs = (DeclChart.read scan first cs).length := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    change (widths scan first c cs (table scan false cs)).sum = _
    rw [table_eq, step_size]
    rfl

theorem entry (cs : List Char) (i : Nat) (h : i ≤ cs.length) :
    (table scan false cs)[i]? = some (count scan false (cs.drop i)) := by
  rw [table_eq, List.getElem?_map, DeclChart.entry scan cs i h, exact]
  rfl

theorem positive (first : Bool) (cs : List Char) :
    0 < count scan first cs ↔ ∃ xs, DeclChart.Segment scan first xs cs := by
  simp only [exact, List.length_pos_iff_exists_mem, DeclChart.complete]

/-! ## Retrieval by position -/

/-- Skip whole blocks by size. Only the chosen block needs to be opened. -/
private def seek {β γ : Type} (block : β → Nat × (Nat → Option γ)) :
    List β → Nat → Option γ
  | [], _ => none
  | x :: xs, k =>
    let b := block x
    if k < b.1 then b.2 k else seek block xs (k - b.1)

private theorem seek_eq {β γ : Type} (block : β → Nat × (Nat → Option γ))
    (f : β → List γ) (xs : List β) (k : Nat)
    (hw : ∀ x ∈ xs, (block x).1 = (f x).length)
    (hr : ∀ x ∈ xs, ∀ j, (block x).2 j = (f x)[j]?) :
    seek block xs k = (xs.flatMap f)[k]? := by
  induction xs generalizing k with
  | nil => simp [seek]
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at hw hr
    simp only [seek, hw.1, List.flatMap_cons]
    split
    · next h => rw [List.getElem?_append_left h, hr.1]
    · next h => rw [List.getElem?_append_right (Nat.le_of_not_lt h), ih _ hw.2 hr.2]

/-- The tail of the count table contains all sizes needed at this position.
Choose the cut, then the local tag, then descend once with the residual index. -/
private def walk : Bool → List Char → List Nat → Nat → Option (List α)
  | _, [], _, k => [([] : List α)][k]?
  | first, c :: cs, rest, k =>
    seek (fun i =>
      let xs := scan first (String.mk (c :: cs.take i))
      let w := rest[i]?.getD 0
      (xs.length * w, fun j =>
        seek (fun x =>
          (w, fun r => (walk false (cs.drop i) (rest.drop i).tail r).map (x :: ·))) xs j))
      (List.range (cs.length + 1)) k
termination_by _ cs _ _ => cs.length
decreasing_by simp; omega

private theorem table_drop (cs : List Char) (i : Nat) (h : i ≤ cs.length) :
    (table scan false cs).drop i = table scan false (cs.drop i) := by
  induction cs generalizing i with
  | nil =>
    have e : i = 0 := Nat.eq_zero_of_le_zero h
    subst i
    rfl
  | cons c cs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.le_of_succ_le_succ h)

private theorem walk_eq (first : Bool) (cs : List Char) (k : Nat) :
    walk scan first cs (table scan false cs).tail k = (DeclChart.read scan first cs)[k]? := by
  cases cs with
  | nil => rw [walk, DeclChart.read]
  | cons c cs =>
    rw [walk, DeclChart.read, DeclChart.step,
        show (table scan false (c :: cs)).tail = table scan false cs from rfl]
    apply seek_eq
    · intro i hi
      have h := Nat.le_of_lt_succ (List.mem_range.mp hi)
      simp only [entry scan cs i h, exact, DeclChart.entry scan cs i h, block_size,
        Option.getD_some]
    · intro i hi j
      have h := Nat.le_of_lt_succ (List.mem_range.mp hi)
      simp only [entry scan cs i h, exact, DeclChart.entry scan cs i h, table_drop scan cs i h,
        Option.getD_some]
      apply seek_eq
      · intro x _
        simp only [List.length_map]
      · intro x _ r
        simp only [walk_eq false (cs.drop i) r, List.getElem?_map]
termination_by cs.length
decreasing_by simp; omega

/-- Read by zero-based position, without building earlier readings.
The initial row of the table is unnecessary for retrieval. -/
def unrank (first : Bool) (cs : List Char) (k : Nat) : Option (List α) :=
  walk scan first cs (table scan false cs.tail) k

theorem unrank_eq (first : Bool) (cs : List Char) (k : Nat) :
    unrank scan first cs k = (DeclChart.read scan first cs)[k]? := by
  cases cs with
  | nil => rw [unrank, walk, DeclChart.read]
  | cons c cs => exact walk_eq scan first (c :: cs) k

theorem unrank_none (first : Bool) (cs : List Char) (k : Nat) :
    unrank scan first cs k = none ↔ count scan first cs ≤ k := by
  rw [unrank_eq, exact, List.getElem?_eq_none_iff]

theorem unrank_iff (first : Bool) (cs : List Char) (xs : List α) :
    (∃ k, unrank scan first cs k = some xs) ↔ DeclChart.Segment scan first xs cs := by
  simp only [unrank_eq, ← List.mem_iff_getElem?, DeclChart.complete]

-- The two divisions of three characters into two pieces give equal labels.
example : count (fun first _ => [first]) true "abc".toList = 4 ∧
    unrank (fun first _ => [first]) true "abc".toList 1 = some [true, false] ∧
    unrank (fun first _ => [first]) true "abc".toList 2 = some [true, false] ∧
    unrank (fun first _ => [first]) true "abc".toList 4 = none := by
  simp only [unrank_eq]
  decide +kernel

end Panini.Whole.DeclChartCount
