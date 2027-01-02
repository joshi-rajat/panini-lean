import Panini.Whole.DeclChartCount
import Panini.Whole.DeclState

/-!
# Rank selection in a state-constrained segmentation chart

Keep the cut order and the local label order of DeclChart. A rejected
transition has width zero. For an allowed transition the width comes
from the remaining suffix in the successor state. The chosen block
alone needs to decode a continuation. The suffix counts are built once
and the recursive descent takes tails of the same table.

Indices start at zero. Repeated labels or coincident segmentations keep
their multiplicities, just as in the filtered list.
-/

namespace Panini.Whole.DeclStateRank
open DeclChartCount (seek seek_eq)
open DeclState (Machine Row allows table)

variable {α β σ : Type}

/-- Skip complete cuts by the sum of their local widths, then skip labels
within the chosen cut. The local scan is shared by both searches. -/
private def choose (cuts : List Nat) (labels : Nat → List α)
    (route : Nat → α → Nat × (Nat → Option β)) (k : Nat) : Option β :=
  seek (fun i =>
    let xs := labels i
    let block := route i
    ((xs.map (fun x => (block x).1)).sum,seek block xs)) cuts k

private theorem choose_eq (cuts : List Nat) (labels : Nat → List α)
    (route : Nat → α → Nat × (Nat → Option β)) (k : Nat)
    (outputs : Nat → α → List β) (p : β → Bool)
    (h : ∀ i ∈ cuts, ∀ x ∈ labels i,
      (route i x).1 = ((outputs i x).filter p).length ∧
      ∀ j, (route i x).2 j = ((outputs i x).filter p)[j]?) :
    choose cuts labels route k =
      ((cuts.flatMap fun i => (labels i).flatMap (outputs i)).filter p)[k]? := by
  simp only [List.filter_flatMap]
  apply seek_eq
  · intro i hi
    rw [List.length_flatMap]
    exact congrArg List.sum (List.map_congr_left fun x hx => (h i hi x hx).1)
  · intro i hi j
    exact seek_eq _ _ _ j (fun x hx => (h i hi x hx).1) (fun x hx => (h i hi x hx).2)

/-- Keep the recursive call under the selected continuation. -/
private def follow (row : σ → Nat) (x : α) (next : Option σ)
    (resume : σ → Nat → Option (List α)) : Nat × (Nat → Option (List α)) :=
  match next with
  | none => (0,fun _ => none)
  | some t => (row t,fun j => (resume t j).map (x :: ·))

variable (scan : Bool → String → List α)

private def walk (a : Machine α σ) :
    σ → Bool → List Char → List (Row σ) → Nat → Option (List α)
  | s,_,[],_,k => if k == 0 && a.accept s then some [] else none
  | s,first,c :: cs,rest,k =>
    choose (List.range (cs.length + 1)) (fun i => scan first (String.mk (c :: cs.take i)))
      (fun i =>
        let row := rest[i]?.getD (fun _ => 0)
        fun x => follow row x (a.step s first x)
          (fun t j => walk a t false (cs.drop i) (rest.drop i).tail j)) k
termination_by _ _ cs _ _ => cs.length
decreasing_by simp; omega

variable [DecidableEq σ] (a : Machine α σ)

private theorem walk_eq (s : σ) (first : Bool) (cs : List Char) (k : Nat) :
    walk scan a s first cs (table scan a cs).tail k =
      ((DeclChart.read scan first cs).filter (allows a s first))[k]? := by
  cases cs with
  | nil =>
    cases h : a.accept s <;> cases k <;> simp [walk,DeclChart.read,allows,h]
  | cons c cs =>
    rw [walk,DeclChart.read,DeclChart.step,
      show (table scan a (c :: cs)).tail = table scan a cs from rfl]
    apply choose_eq
    intro i hi x _
    have h := Nat.le_of_lt_succ (List.mem_range.mp hi)
    simp only [DeclState.entry scan a cs i h,DeclChart.entry scan cs i h,
      DeclState.table_drop scan a cs i h,Option.getD_some,DeclState.push]
    cases a.step s first x with
    | none => simp [follow]
    | some t =>
      simp only [follow,List.length_map,DeclState.exact,List.getElem?_map,
        walk_eq t false (cs.drop i),forall_const,and_self]
termination_by cs.length
decreasing_by all_goals (simp; omega)

/-- Decode just the requested zero-based reading. At the top level
only the proper suffixes need a row of counts for every state. -/
def unrank (s : σ) (first : Bool) (cs : List Char) (k : Nat) : Option (List α) :=
  walk scan a s first cs (table scan a cs.tail) k

-- connects: Panini.Whole.DeclState | Panini.Whole.DeclChartCount | exact | Retrieve one accepted segmentation in the order of the filtered chart by skipping cuts and labels using successor-state counts.
theorem exact (s : σ) (first : Bool) (cs : List Char) (k : Nat) :
    unrank scan a s first cs k =
      ((DeclChart.read scan first cs).filter (allows a s first))[k]? := by
  cases cs with
  | nil => simpa only [unrank,walk] using walk_eq scan a s first [] k
  | cons c cs => exact walk_eq scan a s first (c :: cs) k

theorem none_iff (s : σ) (first : Bool) (cs : List Char) (k : Nat) :
    unrank scan a s first cs k = none ↔ DeclState.count scan a s first cs ≤ k := by
  rw [exact,DeclState.exact,List.getElem?_eq_none_iff]

theorem reaches (s : σ) (first : Bool) (cs : List Char) (xs : List α) :
    (∃ k, unrank scan a s first cs k = some xs) ↔
      DeclChart.Segment scan first xs cs ∧ allows a s first xs = true := by
  simp only [exact,← List.mem_iff_getElem?,List.mem_filter,DeclChart.complete]

/-- Each span may be marked or plain. Accept exactly one mark,
rejecting a second mark immediately. -/
private def once : Machine Bool Bool where
  states := [false,true]
  covers s := by cases s <;> simp
  step s _ mark := if s && mark then none else some (s || mark)
  accept s := s

private def atIndex := unrank (fun _ _ => [false,true]) once false true "abc".toList

/-- Two different cuts produce the same two labels at ranks 2 and 5. -/
example :
    atIndex 0 = some [false,false,true] ∧
    atIndex 2 = some [false,true] ∧ atIndex 5 = some [false,true] ∧
    atIndex 7 = some [true] ∧ atIndex 8 = none ∧
    unrank (fun _ _ => []) once false true [] 0 = none ∧
    unrank (fun _ _ => []) once true false [] 0 = some [] := by
  simp only [atIndex,exact]
  decide +kernel

end Panini.Whole.DeclStateRank
