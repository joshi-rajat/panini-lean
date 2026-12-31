import Panini.Whole.StackIndex

namespace Panini.Whole.CausalHi

/-!
# One or more protected verbs in a series

A true bit in the input means the lowered contour is available
and distinct. In an output a true bit means preserve the contour.
The second state asks for at least one preservation still to come.
-/

def masks (need : Bool) : List Bool → List (List Bool)
  | [] => if need then [] else [[]]
  | x :: xs =>
    Stack.extend true true (masks false xs) ++ Stack.extend false x (masks need xs)

def Fits : List Bool → List Bool → Prop
  | [],[] => True
  | x :: xs,v :: vs => (v = false → x = true) ∧ Fits xs vs
  | _,_ => False

theorem allowed (need : Bool) (xs vs : List Bool) :
    vs ∈ masks need xs ↔ Fits xs vs ∧ (need = true → true ∈ vs) := by
  induction xs generalizing need vs with
  | nil => cases need <;> cases vs <;> simp [masks,Fits]
  | cons x xs ih =>
    rw [masks,List.mem_append,Stack.extended,Stack.extended]
    cases vs with
    | nil => simp [Fits]
    | cons v vs => cases v <;> simp [Fits,ih,and_assoc]

theorem distinct (need : Bool) (xs : List Bool) : (masks need xs).Nodup := by
  induction xs generalizing need with
  | nil => cases need <;> decide
  | cons x xs ih => exact Stack.disjoint true x (ih false) (ih need)

def table : List Bool → Stack.Index × Stack.Index
  | [] => (Stack.singleton,Stack.empty)
  | x :: xs =>
    let t := table xs
    let yes := Stack.push true true t.1
    (Stack.join yes (Stack.push false x t.1),Stack.join yes (Stack.push false x t.2))

theorem indexed (xs : List Bool) :
    (table xs).1.Realizes (masks false xs) ∧ (table xs).2.Realizes (masks true xs) := by
  induction xs with
  | nil => exact ⟨Stack.at_end,Stack.no_entry⟩
  | cons x xs ih =>
    exact ⟨Stack.concatenated (Stack.prepended true true ih.1) (Stack.prepended false x ih.1),
      Stack.concatenated (Stack.prepended true true ih.1) (Stack.prepended false x ih.2)⟩

def independent (xs : List Bool) := 2 ^ xs.count true

theorem count_free (xs : List Bool) : (masks false xs).length = independent xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;>
    simp [masks,Stack.extend_length,ih,independent,List.count_cons,Nat.pow_succ,Nat.mul_two]

/-- If even one verb is forced to keep its pitch, every combination
of the other decisions satisfies the joint condition. -/
theorem count_joint (xs : List Bool) :
    (masks true xs).length + (if false ∈ xs then 0 else 1) = independent xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x
    · simp [masks,Stack.extend_length,count_free,independent,List.count_cons]
    · rw [masks,List.length_append,Stack.extend_length,Stack.extend_length,count_free]
      have h : independent (true :: xs) = independent xs + independent xs := by
        simp [independent,List.count_cons,Nat.pow_succ,Nat.mul_two]
      simp [h,Nat.add_assoc,ih]

end Panini.Whole.CausalHi
