import Panini.Whole.Unpack

/-!
# Which numbers survive a compound?

Change just the number fields of the lexical entries in a fixed tree.
Only the last one has to stay fixed. Distinct trees here include their
token annotations. The argument does not multiply the number of
semantic readings in the absence of support for those annotations.
-/

namespace Panini.Whole.CompoundText
open Nested Batch
open B063 (Count)

def setNumber (v : Token) (n : Count) := {v with number := n}

def strip (v : Token) := setNumber v .sg

def forget : Tree → Tree
  | .leaf v => .leaf (strip v)
  | .node a b => .node (forget a) (forget b)

def combine (xs ys : List Tree) :=
  xs.flatMap fun x => ys.map (Tree.node x)

theorem combination (xs ys : List Tree) (a b : Tree) :
    .node a b ∈ combine xs ys ↔ a ∈ xs ∧ b ∈ ys := by
  simp [combine,List.mem_flatMap,List.mem_map]

theorem product_size (xs ys : List Tree) :
    (combine xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [combine]
  | cons x xs h =>
    change ((ys.map (Tree.node x)) ++ combine xs ys).length = _
    rw [List.length_append,List.length_map,h,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem no_copies {xs ys : List Tree} (h : xs.Nodup) (k : ys.Nodup) :
    (combine xs ys).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro t _
    exact List.pairwise_map.mpr (k.imp fun ne e => ne (Tree.node.inj e).2)
  · refine h.imp ?_
    intro a b ne i hi j hj e
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hj
    exact ne (Tree.node.inj e).1

def variants (keep : Bool) : Tree → List Tree
  | .leaf v =>
    if keep then [.leaf v] else
      [.leaf (setNumber v .sg),.leaf (setNumber v .du),.leaf (setNumber v .pl)]
  | .node a b => combine (variants false a) (variants keep b)

theorem repeat_free (t : Tree) (keep : Bool) : (variants keep t).Nodup := by
  induction t generalizing keep with
  | leaf v => cases keep <;> simp [variants,setNumber]
  | node a b l r => exact no_copies (l false) (r keep)

def slots (keep : Bool) (t : Tree) :=
  if keep then t.front.length else t.tokens.length

theorem variant_count (t : Tree) (keep : Bool) :
    (variants keep t).length = 3 ^ slots keep t := by
  induction t generalizing keep with
  | leaf v => cases keep <;> rfl
  | node a b l r =>
    rw [variants,product_size,l,r]
    cases keep <;> simp [slots,Tree.front,Tree.tokens,Nat.pow_add]

theorem keeps (a b : Token) :
    strip a = strip b ∧ a.number = b.number ↔ a = b := by
  cases a
  cases b
  simp [strip,setNumber,and_assoc]

theorem leaf_cases (a b : Token) :
    .leaf a ∈ variants false (.leaf b) ↔ strip a = strip b := by
  constructor
  · simp only [variants,Bool.false_eq_true,if_false,List.mem_cons,List.not_mem_nil,or_false,
      Tree.leaf.injEq]
    rintro (rfl|rfl|rfl) <;> rfl
  · intro h
    have e : a = setNumber b a.number := (keeps ..).mp ⟨h,rfl⟩
    rw [e]
    cases a.number <;> simp [variants]

theorem variants_iff (a b : Tree) (keep : Bool) :
    a ∈ variants keep b ↔ forget a = forget b ∧
      (keep = true → a.head.number = b.head.number) := by
  induction b generalizing a keep with
  | leaf v =>
    cases a with
    | leaf w =>
      cases keep
      · simp [leaf_cases,forget]
      · simp [variants,forget,Tree.head,keeps]
    | node _ _ => cases keep <;> simp [variants,forget]
  | node l r i j =>
    cases a with
    | leaf _ => simp [variants,combine,List.mem_flatMap,List.mem_map,forget]
    | node a b =>
      rw [variants,combination,i,j]
      simp [forget,Tree.head,and_assoc]

end Panini.Whole.CompoundText
