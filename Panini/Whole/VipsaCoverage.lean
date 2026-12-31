import Panini.Whole.VipsaEvidence

/-!
# What kind of additional evidence can establish a distributive reading?
-/

namespace Panini.Whole.Vipsa
open Certified Repetition

def Claims (x : Scene) (k : Key) (f : Form) (d : List String) :=
  ∃ p, (k,p) ∈ generate x f d

theorem claims (x : Scene) (k : Key) (f : Form) (d : List String) :
    Claims x k f d ↔ Covers x k := by
  simp [Claims,complete]

/-- Any order and any multiplicity of records give the same judgments. -/
theorem invariant {x y : Scene} {k : Key}
    (targets : ∀ i, i ∈ x.targets ↔ i ∈ y.targets)
    (facts : ∀ i ∈ x.targets, (k,i) ∈ x.records ↔ (k,i) ∈ y.records)
    (f : Form) (d : List String) (p : Echo.Pair) :
    (k,p) ∈ generate x f d ↔ (k,p) ∈ generate y f d := by
  rw [complete,complete]
  have j : Many x.targets ↔ Many y.targets := by simp only [Many,targets]
  simp only [Covers,j,← targets]
  exact and_congr_left fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun i => forall_congr' fun h => facts i h

def withdraw (x : Scene) (a : Key × Nat) :=
  {x with records := x.records.filter (· != a)}

theorem essential {x : Scene} {k : Key} {f d} (h : Claims x k f d) (v : Key) (i : Nat) :
    ¬ Claims (withdraw x (v,i)) k f d ↔ v = k ∧ i ∈ x.targets := by
  obtain ⟨a,b,c⟩ := (claims ..).mp h
  rw [claims]
  constructor
  · intro m
    by_cases j : v = k
    · refine ⟨j,Classical.byContradiction fun y => m ⟨a,b,fun n z =>
        List.mem_filter.mpr ⟨c n z,?_⟩⟩⟩
      have p : n ≠ i := by rintro rfl; contradiction
      simp [p]
    · apply False.elim
      apply m
      exact ⟨a,b,fun n z => List.mem_filter.mpr ⟨c n z,by simp [Ne.symm j]⟩⟩
  · rintro ⟨rfl,l⟩ ⟨_,_,t⟩
    have u := (List.mem_filter.mp (t i l)).2
    simp at u

def merge (x : Scene) (ys : List (Key × Nat)) :=
  {x with records := x.records ++ ys}

def Missing (x : Scene) (k : Key) (i : Nat) :=
  i ∈ x.targets ∧ (k,i) ∉ x.records

theorem repair (x : Scene) (ys : List (Key × Nat)) (k : Key) (f : Form) (d : List String) :
    Claims (merge x ys) k f d ↔
      (k.relation = .action ∨ k.relation = .quality) ∧ Many x.targets ∧
      ∀ i, Missing x k i → (k,i) ∈ ys := by
  rw [claims]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro q i ⟨a,j⟩
    exact (List.mem_append.mp (q i a)).resolve_left j
  · intro q i a
    by_cases b : (k,i) ∈ x.records
    · exact List.mem_append_left _ b
    · exact List.mem_append_right _ (q i ⟨a,b⟩)

end Panini.Whole.Vipsa
