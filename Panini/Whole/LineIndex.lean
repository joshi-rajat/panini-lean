import Panini.Whole.LineCheck
import Panini.Whole.StackIndex

/-!
# Request a spelling by number and replay in an independent order

Index the distinct outputs. Build one shared suffix index for
the remaining words. At lookup time skip whole branches by size.
-/

namespace Panini.Whole.Line
open Approach

structure Index where
  size : Nat
  get : Nat → Option String

def empty : Index := ⟨0,fun _ => none⟩
def endIndex : Index := ⟨1,fun i => if i = 0 then some "" else none⟩

def extend (b : String) (t : Index) (u : Index) : Index :=
  ⟨t.size + u.size,fun i =>
    if i < t.size then (t.get i).map (b ++ ·) else u.get (i-t.size)⟩

def combine (b : String) (t : Index) : List String → Index
  | [] => empty
  | x :: xs => extend (b ++ x) t (combine b t xs)

def index : State → Index
  | [] => endIndex
  | c :: s => combine c.entry.stem.body (index s) (menu c s)

def Stores (t : Index) (xs : List String) :=
  t.size = xs.length ∧ ∀ i, t.get i = xs[i]?

theorem block {t : Index} {ys : List String} (h : Stores t ys) (b : String) (xs : List String) :
    Stores (combine b t xs) (prepend b xs ys) := by
  induction xs with
  | nil => simp [Stores,combine,empty,prepend]
  | cons x xs ih =>
    simp only [Stores,prepend,List.flatMap_cons,combine,extend,List.length_append,List.length_map]
    unfold prepend at ih
    simp [h.1,ih.1,h.2,ih.2,List.getElem?_append]

theorem indexed (s : State) : Stores (index s) (texts s) := by
  induction s with
  | nil =>
    refine ⟨rfl,?_⟩
    intro i
    cases i <;> simp [index,endIndex,texts]
  | cons c s ih => exact block ih _ _

theorem overflow (s : State) (i : Nat) :
    (index s).get i = none ↔ 2 ^ bits s ≤ i := by
  rw [(indexed s).2,List.getElem?_eq_none_iff,binary]

theorem address (s : State) (w : String) :
    read s w.data = true ↔ ∃ i, (index s).get i = some w ∧
      ∀ j, (index s).get j = some w → j = i := by
  simp only [scan,(indexed s).2]
  constructor
  · intro h
    obtain ⟨i,j⟩ := List.mem_iff_getElem?.mp h
    exact ⟨i,j,fun _ k => Stack.one_index (distinct _) k j⟩
  · exact fun ⟨_,k,_⟩ => List.mem_iff_getElem?.mpr ⟨_,k⟩

theorem arbitrary (es : List Entry) (i : Nat) (o : List Nat) :
    (((index (initial es)).get i).bind (replay (initial es) o)).isSome = true ↔
      i < 2 ^ contacts es ∧ o.Perm (List.range es.length) := by
  have y := overflow (initial es) i
  rw [choices] at y
  cases k : (index (initial es)).get i with
  | none =>
    simp [Nat.not_lt.mpr (y.mp k)]
  | some w =>
    have z : i < 2 ^ contacts es := Nat.lt_of_not_ge (fun j => by rw [y.mpr j] at k; contradiction)
    have m : w ∈ texts (initial es) :=
      List.mem_iff_getElem?.mpr ⟨i,by rwa [← (indexed _).2]⟩
    change (replay (initial es) o w).isSome = true ↔ _
    rw [success,scan,numbered]
    simp [m,z]

end Panini.Whole.Line
