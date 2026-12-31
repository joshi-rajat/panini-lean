import Panini.Whole.LineContact

/-!
# Apply one still open contact in the live line

Index slots from the left. An edited slot remains in place. There
are no actions on a settled slot or outside the line. The permutation
law retains the identity of every unresolved site, not just its count.
-/

namespace Panini.Whole.Line

def pending : State → List Nat
  | [] => []
  | c :: s =>
    let rest := (pending s).map Nat.succ
    if c.result.isNone then 0 :: rest else rest

def edit : State → Nat → List State
  | [],_ => []
  | c :: s,0 =>
    if c.result.isNone then (changes s).map fun z => {c with result := some z} :: s else []
  | c :: s,i+1 => (edit s i).map (c :: ·)

theorem numbered (xs : List Entry) : pending (initial xs) = List.range xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.length_cons,List.range_succ_eq_map,← ih]
    rfl

theorem zero (c : Cell) (s : State) :
    0 ∈ pending (c :: s) ↔ c.result.isNone = true := by
  cases h : c.result <;> simp [pending,h]

theorem successor (c : Cell) (s : State) (i : Nat) :
    i+1 ∈ pending (c :: s) ↔ i ∈ pending s := by
  cases h : c.result <;> simp [pending,h]

theorem possible (s : State) (i : Nat) : i ∈ pending s ↔ ∃ t, t ∈ edit s i := by
  induction s generalizing i with
  | nil => simp [pending,edit]
  | cons c s ih =>
    cases i with
    | zero =>
      rw [zero,edit]
      obtain ⟨z,h⟩ := live s
      split
      · exact iff_of_true ‹_› ⟨_,List.mem_map_of_mem h⟩
      · simp_all
    | succ i =>
      rw [successor,ih,edit]
      exact ⟨fun ⟨_,h⟩ => ⟨_,List.mem_map_of_mem h⟩,fun ⟨_,h⟩ => by
        obtain ⟨t,k,_⟩ := List.mem_map.mp h
        exact ⟨t,k⟩⟩

theorem moves {s t : State} {i : Nat} (h : t ∈ edit s i) :
    (pending s).Perm (i :: pending t) := by
  induction s generalizing t i with
  | nil => simp [edit] at h
  | cons c s ih =>
    cases i with
    | zero =>
      rw [edit] at h
      split at h
      · rename_i k
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
        simp [pending,k]
      · contradiction
    | succ i =>
      rw [edit] at h
      obtain ⟨_,k,rfl⟩ := List.mem_map.mp h
      have e := (ih k).map Nat.succ
      simp only [List.map_cons] at e
      simp only [pending]
      split
      · exact (e.cons 0).trans (List.Perm.swap ..)
      · exact e

theorem decreases {s t : State} {i : Nat} (h : t ∈ edit s i) :
    (pending s).length = (pending t).length + 1 := (moves h).length_eq

theorem entries {s t : State} {i : Nat} (h : t ∈ edit s i) :
    t.map Cell.entry = s.map Cell.entry := by
  induction s generalizing i t with
  | nil => simp [edit] at h
  | cons c s ih =>
    cases i with
    | zero =>
      rw [edit] at h
      split at h
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
        rfl
      · contradiction
    | succ i =>
      rw [edit] at h
      obtain ⟨_,k,rfl⟩ := List.mem_map.mp h
      rw [List.map_cons,List.map_cons,ih k]

end Panini.Whole.Line
