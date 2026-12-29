import Std

/-!
# Aṣṭādhyāyī numbering and work batches

The 32 counts below summarize the numeric fields `a`, `p`, `n` of the 3983-row
inventory from ashtadhyayi-com/data at revision
`1ad4bfdf66bf73763e4be689d37382e46288bfe4`. The counts and the convention
that each pāda starts at 1 are input data. All coverage and uniqueness
results here concern references in this numbering. They make no claims
about the wording, interpretation or implementation of any grammatical rule.

References are one-based. Ordinals, linear pāda indices and batch indices
are zero-based.
-/

namespace Panini.Catalog

/-- One row for each adhyāya, in pāda order. -/
def padaSizes : List Nat := [
   75,  73,  93, 110,
   72,  38,  73,  85,
  150, 188, 176, 117,
  178, 145, 168, 144,
  136, 140, 119, 160,
  223, 199, 139, 175,
  103, 118, 120,  97,
   74, 108, 119,  68
]

theorem pada_count : padaSizes.length = 32 := by decide
theorem pada_positive : ∀ x ∈ padaSizes, 0 < x := by decide
theorem sutra_count : padaSizes.sum = 3983 := by decide

/-- A citation `a.p.n` (adhyāya, pāda, sūtra), with all three components starting at 1. -/
structure Ref where
  a : Nat
  p : Nat
  n : Nat
  deriving Repr, DecidableEq

def padaIndex (r : Ref) : Nat := (r.a - 1) * 4 + (r.p - 1)

private def sizeAt (xs : List Nat) (j : Nat) : Nat := xs[j]?.getD 0

def padaSize (j : Nat) : Nat := sizeAt padaSizes j

def valid (r : Ref) : Prop :=
  1 ≤ r.a ∧ r.a ≤ 8 ∧ 1 ≤ r.p ∧ r.p ≤ 4 ∧ 1 ≤ r.n ∧ r.n ≤ padaSize (padaIndex r)

instance (r : Ref) : Decidable (valid r) := by unfold valid; infer_instance

/-- Use on a valid reference. Skip the preceding pādas and add the local offset. -/
def ordinal (r : Ref) : Nat := (padaSizes.take (padaIndex r)).sum + (r.n - 1)

/-- Split an ordinal into a block index and an offset. A position past the end
lands in a sentinel block whose index equals the length of the list. -/
private def locate : List Nat → Nat → Nat × Nat
  | [], i => (0, i)
  | x :: xs, i =>
    if i < x then (0, i)
    else
      let t := locate xs (i - x)
      (t.1 + 1, t.2)

/-- The two directions of the block lookup, for any list of block sizes. -/
private theorem locate_spec (xs : List Nat) (i j k : Nat) :
    i < xs.sum ∧ locate xs i = (j, k) ↔
    k < sizeAt xs j ∧ (xs.take j).sum + k = i := by
  induction xs generalizing i j with
  | nil => simp [sizeAt]
  | cons x xs ih =>
    cases j with
    | zero =>
      by_cases h : i < x <;> simp [locate, h, sizeAt] <;> omega
    | succ j =>
      by_cases h : i < x
      · simp [locate, h, sizeAt]; omega
      have step := ih (i - x) j
      simp only [List.sum_cons, locate, if_neg h, Prod.ext_iff, Nat.succ.injEq,
        List.take_succ_cons, sizeAt, List.getElem?_cons_succ] at step ⊢
      omega

private theorem index_lt {xs : List Nat} {j k : Nat} (h : k < sizeAt xs j) :
    j < xs.length := by
  by_cases ht : xs.length ≤ j
  · simp [sizeAt, List.getElem?_eq_none ht] at h
  omega

private def fromSlot (j k : Nat) : Ref := ⟨j / 4 + 1, j % 4 + 1, k + 1⟩

private theorem index_fromSlot (j k : Nat) : padaIndex (fromSlot j k) = j := by
  simp [padaIndex, fromSlot]
  omega

/-- Decode an ordinal below 3983. At most 32 blocks are visited. -/
def atOrdinal (i : Nat) : Ref :=
  let t := locate padaSizes i
  fromSlot t.1 t.2

theorem atOrdinal_spec {i : Nat} (hi : i < 3983) :
    valid (atOrdinal i) ∧ ordinal (atOrdinal i) = i := by
  rw [← sutra_count] at hi
  let t := locate padaSizes i
  obtain ⟨hk, he⟩ := (locate_spec padaSizes i t.1 t.2).mp ⟨hi, rfl⟩
  have hj := index_lt hk
  rw [pada_count] at hj
  change valid (fromSlot t.1 t.2) ∧ ordinal (fromSlot t.1 t.2) = i
  simp only [valid, ordinal, index_fromSlot, padaSize]
  simp only [fromSlot, Nat.add_sub_cancel]
  omega

theorem ordinal_spec {r : Ref} (hr : valid r) :
    ordinal r < 3983 ∧ atOrdinal (ordinal r) = r := by
  obtain ⟨ha, _, hp, hp', hn, hn'⟩ := hr
  have h : r.n - 1 < sizeAt padaSizes (padaIndex r) := by
    unfold padaSize at hn'
    omega
  obtain ⟨hlt, he⟩ := (locate_spec padaSizes (ordinal r) (padaIndex r) (r.n - 1)).mpr
    ⟨h, rfl⟩
  rw [sutra_count] at hlt
  refine ⟨hlt, ?_⟩
  simp only [atOrdinal, he, fromSlot]
  cases r
  simp only [padaIndex, Ref.mk.injEq] at *
  omega

/-- A whole interval of consecutive citations, in the source numbering. -/
private def entries (start len : Nat) : List Ref := (List.range' start len).map atOrdinal

def refs : List Ref := entries 0 3983

private theorem entries_nodup {s n : Nat} (h : s + n ≤ 3983) : (entries s n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [entries, List.length_map, List.length_range'] at hi hj
  simp only [entries, List.getElem_map, List.getElem_range', Nat.one_mul] at eq
  have e := congrArg ordinal eq
  rw [(atOrdinal_spec (i := s + i) (by omega)).2,
      (atOrdinal_spec (i := s + j) (by omega)).2] at e
  omega

theorem refs_length : refs.length = 3983 := by simp [refs, entries]
theorem refs_nodup : refs.Nodup := entries_nodup (by decide)

theorem mem_refs (r : Ref) : r ∈ refs ↔ valid r := by
  simp only [refs, entries, ← List.range_eq_range', List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact (atOrdinal_spec hi).1
  · intro h
    exact ⟨ordinal r, ordinal_spec h⟩

theorem catalog_exact :
    refs.length = 3983 ∧ refs.Nodup ∧ ∀ r, r ∈ refs ↔ valid r :=
  ⟨refs_length, refs_nodup, mem_refs⟩

/-! ## Work batches

The first 183 batches cover 3660 ordinals. The remaining 17 cover 323.
Beyond the 200th batch the slices are empty.
-/

def batchSize (b : Nat) : Nat :=
  if b < 183 then 20 else if b < 200 then 19 else 0

def batchStart (b : Nat) : Nat :=
  if b < 183 then b * 20 else if b < 200 then 3660 + (b - 183) * 19 else 3983

def batchOf (i : Nat) : Nat :=
  if i < 3660 then i / 20 else 183 + (i - 3660) / 19

def batch (b : Nat) : List Ref := entries (batchStart b) (batchSize b)

theorem batch_length (b : Nat) : (batch b).length = batchSize b := by
  simp [batch, entries]

/-- Exactly the indices 0 through 199 have work assigned. -/
theorem batch_nonempty (b : Nat) : 0 < (batch b).length ↔ b < 200 := by
  rw [batch_length]
  unfold batchSize
  repeat' split
  all_goals omega

theorem batch_consecutive (b : Nat) :
    batchStart (b + 1) = batchStart b + batchSize b := by
  unfold batchStart batchSize
  repeat' split
  all_goals omega

theorem batch_end_le (b : Nat) : batchStart b + batchSize b ≤ 3983 := by
  rw [← batch_consecutive]
  unfold batchStart
  repeat' split
  all_goals omega

theorem batch_nodup (b : Nat) : (batch b).Nodup :=
  entries_nodup (batch_end_le b)

theorem batchOf_lt {i : Nat} (hi : i < 3983) : batchOf i < 200 := by
  unfold batchOf
  split <;> omega

/-- Each ordinal lies in exactly its assigned half-open interval. -/
theorem batch_spec (i b : Nat) :
    batchStart b ≤ i ∧ i < batchStart b + batchSize b ↔
      i < 3983 ∧ batchOf i = b := by
  unfold batchStart batchSize batchOf
  repeat' split
  all_goals omega

theorem mem_batch (r : Ref) (b : Nat) :
    r ∈ batch b ↔ valid r ∧ batchOf (ordinal r) = b := by
  simp only [batch, entries, List.mem_map, List.mem_range', Nat.one_mul]
  constructor
  · rintro ⟨i, ⟨k, hk, he⟩, rfl⟩
    obtain ⟨hi, hb⟩ := (batch_spec i b).mp (by omega)
    rw [(atOrdinal_spec hi).2]
    exact ⟨(atOrdinal_spec hi).1, hb⟩
  · rintro ⟨hr, hb⟩
    obtain ⟨hi, he⟩ := ordinal_spec hr
    have := (batch_spec (ordinal r) b).mpr ⟨hi, hb⟩
    exact ⟨ordinal r, ⟨ordinal r - batchStart b, by omega, by omega⟩, he⟩

/-- Every eligible citation belongs to one and only one of the 200 batches. -/
theorem batch_partition {r : Ref} (hr : valid r) :
    ∃ b, b < 200 ∧ r ∈ batch b ∧ ∀ c, r ∈ batch c → c = b :=
  ⟨batchOf (ordinal r), batchOf_lt (ordinal_spec hr).1, (mem_batch r _).mpr ⟨hr, rfl⟩,
    fun c hc => ((mem_batch r c).mp hc).2.symm⟩

private theorem batch_prefix (n : Nat) :
    (List.range n).flatMap batch = entries 0 (batchStart n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, batch_consecutive]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, batch, entries,
      ← List.map_append]
    exact congrArg (List.map atOrdinal)
      (by simpa using (List.range'_append (s := 0) (step := 1)
        (m := batchStart n) (n := batchSize n)))

/-- Concatenation preserves the complete citation order, including all boundaries. -/
theorem batches_flatten : (List.range 200).flatMap batch = refs := by
  rw [batch_prefix]
  rfl

end Panini.Catalog
