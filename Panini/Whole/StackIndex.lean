import Panini.Whole.StackCount

/-!
# Direct access to a reading by number

The suffix table retains two counts and two lookup functions at each
position. A lookup follows one choice per position, subtracting the
size of the earlier branch when taking the later branch. The functions
share the tables for the remaining tokens.
-/

namespace Panini.Whole.Stack
open Batch Certified.Particles
open B017 (Register)

structure Index where
  size : Nat
  get : Nat → Option (List Bool)

def Index.Realizes (t : Index) (l : List (List Bool)) :=
  t.size = l.length ∧ ∀ i, t.get i = l[i]?

def empty : Index := ⟨0,fun _ => none⟩
def singleton : Index := ⟨1,fun i => if i = 0 then some [] else none⟩

def push (v test : Bool) (t : Index) : Index :=
  if test then ⟨t.size,fun i => (t.get i).map (v :: ·)⟩ else empty

def join (s t : Index) : Index :=
  ⟨s.size + t.size,fun i => if i < s.size then s.get i else t.get (i - s.size)⟩

theorem no_entry : empty.Realizes [] := by simp [Index.Realizes,empty]

theorem at_end : singleton.Realizes [[]] := by
  refine ⟨rfl,?_⟩
  intro i
  cases i <;> simp [singleton]

theorem prepended {t : Index} {xs : List (List Bool)} (v b : Bool) (h : t.Realizes xs) :
    (push v b t).Realizes (extend v b xs) := by
  cases b
  · exact no_entry
  · simp [Index.Realizes,push,extend,h.1,h.2]

theorem concatenated {s t : Index} {xs ys : List (List Bool)}
    (h : s.Realizes xs) (k : t.Realizes ys) : (join s t).Realizes (xs ++ ys) := by
  simp [Index.Realizes,join,h.1,k.1,h.2,k.2,List.getElem?_append]

def table (r : Register) (a : Action) (b : Bool) : List Token → Index × Index
  | [] => (singleton,singleton)
  | x :: xs =>
    let tail := table r a b xs
    let yes := push true (allow a b x true) tail.1
    let no := push false (allow a b x false) tail.2
    let both := join yes no
    (both,if r == .vedic then both else no)

theorem builds (r : Register) (a : Action) (b : Bool) (xs : List Token) :
    (table r a b xs).1.Realizes (paths r a b true xs) ∧
    (table r a b xs).2.Realizes (paths r a b false xs) := by
  induction xs with
  | nil => exact ⟨at_end,at_end⟩
  | cons x xs ih =>
    rw [table,paths_step,paths_step]
    have yes := prepended true (allow a b x true) ih.1
    have no := prepended false (allow a b x false) ih.2
    cases r
    · exact ⟨concatenated yes no,no⟩
    · exact ⟨concatenated yes no,concatenated yes no⟩

def build (r : Register) (a : Action) (b : Bool) (xs : List Token) :=
  if b then (table r a b xs).1 else (table r a b xs).2

theorem direct (r : Register) (a : Action) (b : Bool) (xs : List Token) :
    (build r a b xs).Realizes (solve r a b xs) := by
  cases b
  · exact (builds ..).2
  · exact (builds ..).1

theorem lookup (r : Register) (a : Action) (b : Bool) (xs : List Token) (vs : List Bool) :
    (∃ i, (build r a b xs).get i = some vs) ↔ Valid r a b xs vs := by
  simp only [(direct r a b xs).2,← List.mem_iff_getElem?,exact]

theorem overflow (r : Register) (a : Action) (b : Bool) (xs : List Token) (i : Nat) :
    (build r a b xs).get i = none ↔ count r a b xs ≤ i := by
  rw [(direct ..).2,count_eq,List.getElem?_eq_none_iff]


theorem one_index {α : Type} {xs : List α} {i j : Nat} {v : α} (u : xs.Nodup)
    (p : xs[i]? = some v) (q : xs[j]? = some v) : i = j := by
  induction xs generalizing i j with
  | nil => simp at p
  | cons x xs ih =>
    obtain ⟨k,t⟩ := List.nodup_cons.mp u
    cases i <;> cases j <;> simp at p q ⊢
    · subst x
      exact k (List.mem_iff_getElem?.mpr ⟨_,q⟩)
    · subst x
      exact k (List.mem_iff_getElem?.mpr ⟨_,p⟩)
    · exact ih t p q

-- connects: Panini.Whole.StackOrder | Panini.Whole.StackSearch | bijective | Each classification satisfying all local scopes and placements has one index, with access independent of the size of the output list.
theorem bijective (r : Register) (a : Action) (b : Bool) (xs : List Token) (vs : List Bool) :
    Valid r a b xs vs ↔ ∃ i, (build r a b xs).get i = some vs ∧
      ∀ j, (build r a b xs).get j = some vs → j = i := by
  rw [← lookup]
  constructor
  · rintro ⟨i,p⟩
    refine ⟨i,p,?_⟩
    intro j q
    rw [(direct ..).2] at p q
    exact one_index (unique ..) q p
  · exact fun ⟨i,p,_⟩ => ⟨i,p⟩

end Panini.Whole.Stack
