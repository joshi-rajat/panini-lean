import Panini.Whole.Greedy

/-!
# Search by supplied readings instead of enumerating all bracketings

Probe each complete interpretation once. A proposed root must match
that same reading and pass the independent checks at every internal
node. Return each tree once even if the input repeats a reading.
-/

namespace Panini.Whole.Nested
open Certified CompoundScope

def confirms (r : List Fact) (t : Tree) :=
  compatible ⟨.word,t.facts,[r]⟩

theorem confirms_iff (r : List Fact) (t : Tree) :
    confirms r t = true ↔ States r t := by
  simp [confirms,exactMeaning.iff_spec,preserves,States]

def candidate (u : Context) (xs : List Token) (r : List Fact) : Option Tree := do
  let t ← one (feed (probe r) [] xs)
  if confirms r t && verify u xs [t] then some t else none

theorem candidate_iff (u : Context) (xs : List Token) (r : List Fact) (t : Tree) :
    candidate u xs r = some t ↔ t ∈ compounds u xs ∧ States r t := by
  have v : t ∈ compounds u xs ↔ verify u xs [t] = true ∧ Compound t := by
    simp [compounds_iff,verifies,Spans,flatten,Valid,and_assoc]
  rw [v]
  constructor
  · intro h
    unfold candidate at h
    cases k : one (feed (probe r) [] xs) with
    | none => simp [k] at h
    | some y =>
      simp only [k,Option.bind_some,Option.bind] at h
      change (if confirms r y && verify u xs [y] then some y else none) = some t at h
      split at h
      · next e =>
        obtain rfl := Option.some.inj h
        rw [Bool.and_eq_true,confirms_iff] at e
        exact ⟨⟨e.2,((one_iff ..).mp k).2⟩,e.1⟩
      · contradiction
  · rintro ⟨⟨p,c⟩,m⟩
    obtain ⟨d,e,_⟩ := (verifies ..).mp p
    simp [flatten] at e
    subst xs
    have a := reconstruct (show Distinct t from d.2.1) m
    have k := (one_iff _ t).mpr ⟨a,c⟩
    simp [candidate,k,(confirms_iff ..).mpr m,p]

def once : List Tree → List Tree
  | [] => []
  | t :: ts => if ts.contains t then once ts else t :: once ts

theorem once_iff (ts : List Tree) (t : Tree) : t ∈ once ts ↔ t ∈ ts := by
  induction ts with
  | nil => simp [once]
  | cons a xs ih =>
    by_cases h : a ∈ xs
    · simp [once,h,ih]
      rintro rfl
      exact h
    · simp [once,h,ih]

theorem once_distinct (ts : List Tree) : (once ts).Nodup := by
  induction ts with
  | nil => exact List.nodup_nil
  | cons t ts ih =>
    by_cases h : t ∈ ts <;> simp [once,h,ih,once_iff]

def fast (u : Context) (xs : List Token) :=
  once ((u.readings (xs.map Token.id)).filterMap (candidate u xs))

theorem fast_iff (u : Context) (xs : List Token) (t : Tree) :
    t ∈ fast u xs ↔ t ∈ compounds u xs := by
  simp only [fast,once_iff,List.mem_filterMap,candidate_iff]
  constructor
  · exact fun ⟨_,_,h,_⟩ => h
  · intro h
    obtain ⟨r,m,v⟩ := bears h
    exact ⟨r,m,h,v⟩

private theorem occurrences {xs : List Tree} (n : xs.Nodup) (t : Tree) :
    xs.count t = if t ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp n
    by_cases e : t = a
    · subst t
      simp [List.count_cons,ih v,u]
    · simp [List.count_cons,ih v,e,Ne.symm e]

-- connects: Panini.Whole.Greedy | Panini.Whole.Forest | agrees | Reconstruction from each proposed meaning finds exactly the same full compounds with the same multiplicity as all shift-reduce histories.
theorem agrees (u : Context) (xs : List Token) : (fast u xs).Perm (compounds u xs) := by
  rw [List.perm_iff_count]
  intro t
  simp only [occurrences (show (fast u xs).Nodup from once_distinct _),
    occurrences (unique_compounds ..),fast_iff]

end Panini.Whole.Nested
