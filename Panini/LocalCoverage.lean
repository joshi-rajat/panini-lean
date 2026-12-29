import Panini.CertificateIndex

/-!
# Which numbers still lack local readings?

The input is any block of distinct certified references. The remaining
list is computed from the edition itself. We show that the two lists
together contain each citation once. This connects a claim of 100%
local coverage to a witness at every valid sūtra number.

This says nothing about which interpretation scholars should prefer
or about the result of composing different rules.
-/

namespace Panini.CertificateIndex.Block
open Catalog
variable {lo hi size : Nat}

def remaining (b : Block lo hi size) : List Ref :=
  refs.filter fun r => !(b.entries.map Entry.ref).contains r

theorem mem_remaining (b : Block lo hi size) (r : Ref) :
    r ∈ b.remaining ↔ valid r ∧ ¬ ∃ e ∈ b.entries, e.ref = r := by
  simp only [remaining,List.mem_filter,mem_refs,Bool.not_eq_true',← Bool.not_eq_true,
    List.contains_iff_mem,List.mem_map]

theorem noDuplicates (b : Block lo hi size) :
    (b.entries.map Entry.ref ++ b.remaining).Nodup := by
  refine List.pairwise_append.mpr ⟨b.unique, List.Pairwise.filter _ refs_nodup, ?_⟩
  intro x hx y hy hxy
  subst y
  exact ((b.mem_remaining _).mp hy).2 (List.mem_map.mp hx)

private theorem count_once {xs : List Ref} {r : Ref}
    (h : xs.Nodup) (hm : r ∈ xs) : xs.count r = 1 := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨hn,hu⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp hm with rfl | ht
    · simp [List.count_cons,List.count_eq_zero_of_not_mem hn]
    · have ne : x ≠ r := fun he => hn (he.symm ▸ ht)
      simp [List.count_cons,ne,Ne.symm ne,ih hu ht]

theorem partition (b : Block lo hi size) :
    (b.entries.map Entry.ref ++ b.remaining).Perm refs := by
  apply List.perm_iff_count.mpr
  intro r
  have hr : r ∈ b.entries.map Entry.ref ++ b.remaining ↔ r ∈ refs := by
    rw [List.mem_append,List.mem_map,b.mem_remaining,mem_refs]
    constructor
    · rintro (⟨e,_,rfl⟩ | ⟨hv,_⟩)
      · exact e.good
      · exact hv
    · intro hv
      by_cases h : ∃ e ∈ b.entries, e.ref = r
      · exact .inl h
      · exact .inr ⟨hv,h⟩
  by_cases h : r ∈ refs
  · rw [count_once b.noDuplicates (hr.mpr h),count_once refs_nodup h]
  · rw [List.count_eq_zero_of_not_mem (mt hr.mp h),List.count_eq_zero_of_not_mem h]

theorem accounting (b : Block lo hi size) :
    size + b.remaining.length = 3983 := by
  have he := b.partition.length_eq
  rwa [List.length_append,List.length_map,b.length,refs_length] at he

theorem every_number_iff (b : Block lo hi size) :
    (∀ r : Ref, valid r → ∃ e ∈ b.entries, e.ref = r) ↔ size = 3983 := by
  have he : b.remaining = [] ↔ size = 3983 := by
    rw [← List.length_eq_zero_iff]
    have ht := b.accounting
    omega
  rw [← he,List.eq_nil_iff_forall_not_mem]
  simp [mem_remaining]

/-- Retrieve the implementation, predicate and proof as a single entry. -/
def lookup (b : Block lo hi size) (r : Ref) : Option Entry :=
  b.entries.find? fun e => e.ref == r

private theorem find_entry (xs : List Entry) (e : Entry)
    (hu : (xs.map Entry.ref).Nodup) (he : e ∈ xs) :
    xs.find? (fun x => x.ref == e.ref) = some e := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at hu
    rcases List.mem_cons.mp he with rfl | hm
    · simp
    · have ne : x.ref ≠ e.ref :=
        fun h => hu.1 (List.mem_map.mpr ⟨e,hm,h.symm⟩)
      simp [List.find?_cons,ne,ih hu.2 hm]

theorem lookup_iff (b : Block lo hi size) (r : Ref) (e : Entry) :
    b.lookup r = some e ↔ e ∈ b.entries ∧ e.ref = r := by
  constructor
  · intro h
    unfold lookup at h
    have matchRef := List.find?_some h
    exact ⟨List.mem_of_find?_eq_some h,beq_iff_eq.mp matchRef⟩
  · rintro ⟨hm,rfl⟩
    exact find_entry _ _ b.unique hm

/-- In a complete block a valid number returns its own local certificate.
No invalid number can be found, even in an incomplete block. -/
theorem lookup_exact (b : Block lo hi size) (hsize : size = 3983) (r : Ref) :
    valid r ↔ ∃ e, b.lookup r = some e ∧ e.ref = r ∧ RuleExact (cite r) e.run e.spec := by
  constructor
  · intro h
    obtain ⟨e,hm,rfl⟩ := b.every_number_iff.mpr hsize r h
    exact ⟨e,(b.lookup_iff _ _).mpr ⟨hm,rfl⟩,rfl,e.verified⟩
  · rintro ⟨e,_,rfl,_⟩
    exact e.good

theorem lookup_invalid (b : Block lo hi size) (r : Ref) (h : ¬ valid r) :
    b.lookup r = none := by
  cases he : b.lookup r with
  | none => rfl
  | some e =>
    obtain ⟨_,rfl⟩ := (b.lookup_iff _ _).mp he
    exact (h e.good).elim

end Panini.CertificateIndex.Block
