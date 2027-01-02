import Std

/-!
# Reading successive segments without a supplied length

The first segment can use a different recognition rule from each later
one. The table stores the entire list of readings for each noninitial
suffix. Only nonempty segments are tried, and we keep each boundary
choice as a separate path even if two divisions would give the same
labels. The proofs are generic in the two local readers.
-/
namespace Panini.Whole.DeclChart

variable {α : Type}
abbrev Columns (α : Type) := List (List α)

variable (scan : Bool → String → List α)

/-- Slot i in the tail table follows i+1 consumed characters. -/
def step (first : Bool) (c : Char) (cs : List Char) (rest : List (Columns α)) : Columns α :=
  (List.range (cs.length + 1)).flatMap fun i =>
    (scan first (String.mk (c :: cs.take i))).flatMap fun x =>
      (rest[i]?.getD []).map (x :: ·)

def chart : List Char → List (Columns α)
  | [] => [[[]]]
  | c :: cs =>
    let rest := chart cs
    step scan false c cs rest :: rest

def read (first : Bool) : List Char → Columns α
  | [] => [[]]
  | c :: cs => step scan first c cs (chart scan cs)

theorem size (cs : List Char) : (chart scan cs).length = cs.length + 1 := by
  induction cs <;> simp_all [chart]

theorem entry (cs : List Char) (i : Nat) (h : i ≤ cs.length) :
    (chart scan cs)[i]? = some (read scan false (cs.drop i)) := by
  induction cs generalizing i with
  | nil =>
    have a : i = 0 := Nat.eq_zero_of_le_zero h
    subst i
    rfl
  | cons c cs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.le_of_succ_le_succ h)

theorem empty (first : Bool) (cs : List Char) : [] ∈ read scan first cs ↔ cs = [] := by
  cases cs <;> simp [read,step]

theorem split (first : Bool) (c : Char) (cs : List Char) (x : α) (xs : List α) :
    x :: xs ∈ read scan first (c :: cs) ↔
    ∃ i ≤ cs.length, x ∈ scan first (String.mk (c :: cs.take i)) ∧
      xs ∈ read scan false (cs.drop i) := by
  simp only [read,step,List.mem_flatMap,List.mem_range,Nat.lt_succ_iff,List.mem_map,
    List.cons.injEq]
  constructor
  · rintro ⟨i,h,_,j,_,k,rfl,rfl⟩
    rw [entry scan cs i h] at k
    exact ⟨i,h,j,k⟩
  · rintro ⟨i,h,j,k⟩
    refine ⟨i,h,_,j,_,?_,rfl,rfl⟩
    rw [entry scan cs i h]
    exact k

theorem cons (first : Bool) (cs : List Char) (x : α) (xs : List α) :
    x :: xs ∈ read scan first cs ↔
      ∃ p t : List Char, p ≠ [] ∧ cs = p ++ t ∧ x ∈ scan first (String.mk p) ∧
        xs ∈ read scan false t := by
  constructor
  · cases cs with
    | nil => simp [read]
    | cons c cs =>
      intro h
      obtain ⟨i,_,a,j⟩ := (split ..).mp h
      exact ⟨c :: cs.take i,cs.drop i,List.cons_ne_nil _ _,by rw [List.cons_append,List.take_append_drop],a,j⟩
  · rintro ⟨_|⟨c,p⟩,t,k,rfl,h,j⟩
    · contradiction
    · rw [List.cons_append,split]
      exact ⟨p.length,by simp,by simpa using h,by simpa using j⟩

theorem positive (first : Bool) (cs : List Char) (xs : List α)
    (h : xs ∈ read scan first cs) : xs.length ≤ cs.length := by
  induction xs generalizing cs first with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨p,t,a,rfl,_,k⟩ := (cons ..).mp h
    have lt := List.length_pos_iff.mpr a
    have b := ih _ _ k
    rw [List.length_cons,List.length_append]
    omega

def Segment : Bool → List α → List Char → Prop
  | _,[],cs => cs = []
  | first,x :: xs,cs => ∃ p t, p ≠ [] ∧ cs = p ++ t ∧
      x ∈ scan first (String.mk p) ∧ Segment false xs t

theorem complete (first : Bool) (xs : List α) (cs : List Char) :
    xs ∈ read scan first cs ↔ Segment scan first xs cs := by
  induction xs generalizing first cs with
  | nil => exact empty ..
  | cons x xs ih => simp only [Segment,cons,ih]

end Panini.Whole.DeclChart
