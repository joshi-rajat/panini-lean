import Panini.Whole.DeclChart

/-!
# Counting the paths accepted by a finite machine

The scanner gives all labels of a nonempty span. The machine sees
one label per span, with the same initial flag as the scanner. A
failed transition rejects the path. After the final span only the
acceptance test remains, also for an empty input.

The table stores a list of state/count pairs for each suffix. Every
candidate cut has one local scan, shared across states. A transition
uses a stored count for the next state at the suffix following that
cut. Duplicate paths in the chart retain their multiplicity. Repeating
a state in the machine's enumeration merely repeats a table entry.
-/

namespace Panini.Whole.DeclState

structure Machine (α σ : Type) where
  states : List σ
  covers : ∀ s, s ∈ states
  step : σ → Bool → α → Option σ
  accept : σ → Bool

variable {α σ : Type}

def allows (a : Machine α σ) (s : σ) (first : Bool) : List α → Bool
  | [] => a.accept s
  | x :: xs =>
    match a.step s first x with
    | none => false
    | some t => allows a t false xs

theorem push (a : Machine α σ) (s : σ) (first : Bool) (x : α) (ys : DeclChart.Columns α) :
    (ys.map (x :: ·)).filter (allows a s first) =
      match a.step s first x with
      | none => []
      | some t => (ys.filter (allows a t false)).map (x :: ·) := by
  rw [List.filter_map]
  cases h : a.step s first x <;> simp [Function.comp_def,allows,h]

abbrev Row (σ : Type) := σ → Nat

/-- Number of permitted continuations of a given next label. -/
def width (a : Machine α σ) (s : σ) (first : Bool) (r : Row σ) (x : α) : Nat :=
  match a.step s first x with
  | none => 0
  | some t => r t

private def finish (a : Machine α σ) (s : σ) : Nat := if a.accept s then 1 else 0

private def gather (scan : Bool → String → List α) (first : Bool)
    (c : Char) (cs : List Char) (rest : List (Row σ)) : List (List α × Row σ) :=
  (List.range (cs.length + 1)).map fun i =>
    (scan first (String.mk (c :: cs.take i)), rest[i]?.getD (fun _ => 0))

private def total (a : Machine α σ) (first : Bool) (cuts : List (List α × Row σ))
    (s : σ) : Nat :=
  (cuts.map fun p => (p.1.map (width a s first p.2)).sum).sum

private def store (a : Machine α σ) (f : Row σ) : List (σ × Nat) :=
  a.states.map fun s => (s,f s)

variable [DecidableEq σ]

private def lookup (pairs : List (σ × Nat)) (s : σ) : Nat := (pairs.lookup s).getD 0

private theorem stored (a : Machine α σ) (f : Row σ) : lookup (store a f) = f := by
  funext s
  have found (xs : List σ) (h : s ∈ xs) :
      (xs.map fun t => (t,f t)).lookup s = some (f s) := by
    induction xs with
    | nil => contradiction
    | cons t xs ih =>
      by_cases eq : s = t
      · subst t
        simp
      · have e : (s == t) = false := by simp [eq]
        simp [List.lookup_cons,e,ih ((List.mem_cons.mp h).resolve_left eq)]
  exact congrArg (fun r : Option Nat => r.getD 0) (found a.states (a.covers s))

variable (scan : Bool → String → List α) (a : Machine α σ)

/-- Noninitial suffixes, including the empty suffix. The evaluation of
each row builds its state/count list before the lookup function is stored. -/
def table : List Char → List (Row σ)
  | [] => [lookup (store a (finish a))]
  | c :: cs =>
    let rest := table cs
    let cuts := gather scan false c cs rest
    lookup (store a (total a false cuts)) :: rest

/-- Only one state is needed at the initial position. -/
def count (s : σ) (first : Bool) : List Char → Nat
  | [] => finish a s
  | c :: cs => total a first (gather scan first c cs (table scan a cs)) s

theorem size (cs : List Char) : (table scan a cs).length = cs.length + 1 := by
  induction cs <;> simp_all [table]

theorem table_drop (cs : List Char) (i : Nat) (h : i ≤ cs.length) :
    (table scan a cs).drop i = table scan a (cs.drop i) := by
  induction cs generalizing i with
  | nil =>
    have e := Nat.eq_zero_of_le_zero h
    subst i
    rfl
  | cons c cs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.le_of_succ_le_succ h)

theorem entry (cs : List Char) (i : Nat) (h : i ≤ cs.length) :
    (table scan a cs)[i]? = some (fun s => count scan a s false (cs.drop i)) := by
  induction cs generalizing i with
  | nil =>
    have e := Nat.eq_zero_of_le_zero h
    subst i
    simp [table,stored,count]
  | cons c cs ih =>
    cases i with
    | zero => simp [table,stored,count]
    | succ i => exact ih i (Nat.le_of_succ_le_succ h)

/-- The stored counts agree with running the deterministic test on
every reading, with exactly the multiplicities of the original chart. -/
theorem exact (s : σ) (first : Bool) (cs : List Char) :
    count scan a s first cs =
      ((DeclChart.read scan first cs).filter (allows a s first)).length := by
  cases cs with
  | nil =>
    cases h : a.accept s <;> simp [count,finish,DeclChart.read,allows,h]
  | cons c cs =>
    rw [count,DeclChart.read,DeclChart.step]
    simp only [total,gather,List.map_map,Function.comp_def,List.filter_flatMap,
      List.length_flatMap]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    have h := Nat.le_of_lt_succ (List.mem_range.mp hi)
    rw [entry scan a cs i h,DeclChart.entry scan cs i h]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    rw [push,width]
    cases a.step s first x with
    | none => rfl
    | some t =>
      rw [List.length_map]
      exact exact t false (cs.drop i)
termination_by cs.length
decreasing_by simp; omega

/- A first true is required. Each later true toggles acceptance.
Both the state list and the first scan contain a repetition. On three
characters the one-, two- and three-span paths contribute 2, 4 and 4. -/
private def parity : Machine Bool Bool where
  states := [true,false,true]
  covers := by decide
  step s first x :=
    if first then (if x then some true else none) else some (if x then !s else s)
  accept := id

private def labels (first : Bool) (_ : String) : List Bool :=
  if first then [true,true,false] else [true,false]

example :
    count labels parity false true "abc".data = 10 ∧
    count labels parity false false "a".data = 1 ∧
    count labels parity false true [] = 0 ∧
    count labels parity true false [] = 1 := by
  decide +kernel

end Panini.Whole.DeclState
