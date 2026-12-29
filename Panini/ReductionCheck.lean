import Panini.ReadingList

/-!
# Checking a proposed transitive reduction of the source pointers

The goal is to preserve which earlier source rows can be reached. The
labels on the links and the individual pieces of text they carry are
kept in the original data. No grammatical redundancy is inferred.

For most rows the proposal is simply the largest source ordinal, if
one exists. Eleven rows propose two sources. Check three independent
conditions on every row. All proposed links must be present. Every
original link must be accounted for by a proposal followed by zero to
three earlier-source links. Each proposed target must be unreachable
from every other immediate source. The proof interprets the Boolean
tests separately.
-/

namespace Panini.Reduction
open ReadingList ScopeData Inheritance

abbrev Graph := Nat → List Nat

def kept (i : Nat) : List Nat :=
  match i with
  | 2 => [1,0]
  | 492 => [491,488]
  | 504 => [503,496]
  | 1595 => [1583,1519]
  | 2806 => [2773,2676]
  | 2807 | 2814 | 2815 | 2817 | 2824 | 2861 => [2805,2773]
  | _ =>
    match earlier i with
    | [] => []
    | a :: rest => [rest.foldl max a]

def covers (u v : Nat) : Bool :=
  u == v || (earlier u).contains v ||
  (earlier u).any fun j =>
    (earlier j).contains v || (earlier j).any fun k => (earlier k).contains v

/-- Failure of this test is inconclusive. Success certifies separation
by ordinal or longest-path rank, with a bounded look ahead. -/
def apart (x y : Nat) : Nat → Bool
  | 0 => x < y || (x != y && depth x ≤ depth y)
  | k+1 => x < y || (x != y && (depth x ≤ depth y ||
      (earlier x).all fun j => apart j y k))

def check (i : Nat) : Bool :=
  let es := earlier i
  let cs := kept i
  decide cs.Nodup &&
    (cs.all fun j => es.contains j) &&
    (es.all fun j => cs.any fun a => covers a j) &&
    (cs.all fun j => es.all fun a => a == j || apart a j 2)

def block (b : Nat) : List Nat :=
  (List.range 64).map (fun k => b*64+k) |>.filter (· < 3983)

def part (g : Graph) (b : Nat) : Nat :=
  ((block b).map fun i => (g i).length).sum

def size (g : Graph) := ((List.range 63).map (part g)).sum

theorem mem_block (i b : Nat) :
    i ∈ block b ↔ i < 3983 ∧ i / 64 = b := by
  simp only [block,List.mem_filter,List.mem_map,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨k,hk,rfl⟩,hi⟩
    exact ⟨hi,by omega⟩
  · intro h
    exact ⟨⟨i%64, by omega, by omega⟩,h.1⟩

end Panini.Reduction
