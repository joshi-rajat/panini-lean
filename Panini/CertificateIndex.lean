import Panini.RuleExact
import Panini.Catalog

/-!
# Counting checked readings

A leaf carries an actual RuleExact proof. Its literal citation must agree
with a valid reference, and its position must agree with the ordinal in
the catalog. Disjoint ordered intervals let us count the leaves without a
quadratic comparison of all pairs. A gap is allowed. The choice of which
interpretations pass textual review remains external to Lean.
-/

namespace Panini.CertificateIndex

open Catalog

def cite (r : Ref) := s!"{r.a}.{r.p}.{r.n}"

/-- Keep the actual implementation, its specification and the proof together. -/
structure Entry where
  ref : Ref
  good : valid ref
  Query : Type
  run : Query → Bool
  spec : Query → Prop
  verified : RuleExact (cite ref) run spec

theorem Entry.in_catalog (e : Entry) : e.ref ∈ refs := (mem_refs e.ref).mpr e.good

/-- The interval is inclusive on the left and exclusive on the right. -/
structure Block (lo hi size : Nat) where
  ordered : lo ≤ hi
  entries : List Entry
  length : entries.length = size
  bounds : ∀ r ∈ entries.map Entry.ref, lo ≤ ordinal r ∧ ordinal r < hi
  unique : (entries.map Entry.ref).Nodup

def leaf (r : Ref) (i : Nat) (h : valid r) (rank : ordinal r = i)
    {Q : Type} {run : Q → Bool} {spec : Q → Prop}
    (proof : RuleExact (cite r) run spec) : Block i (i+1) 1 where
  ordered := by omega
  entries := [⟨r, h, Q, run, spec, proof⟩]
  length := rfl
  bounds := by simp [rank]
  unique := by simp

def join {a b c d m n : Nat} (x : Block a b m) (y : Block c d n)
    (disjoint : b ≤ c) : Block a d (m+n) where
  ordered := Nat.le_trans x.ordered (Nat.le_trans disjoint y.ordered)
  entries := x.entries ++ y.entries
  length := by simp [x.length,y.length]
  bounds := by
    intro r h
    rw [List.map_append, List.mem_append] at h
    rcases h with h | h
    · have hx := x.bounds r h
      have hy := y.ordered
      omega
    · have hy := y.bounds r h
      have hx := x.ordered
      omega
  unique := by
    rw [List.map_append]
    apply List.pairwise_append.mpr
    refine ⟨x.unique,y.unique,?_⟩
    intro r hr u hu eq
    subst u
    have hx := x.bounds r hr
    have hy := y.bounds r hu
    omega

end Panini.CertificateIndex
