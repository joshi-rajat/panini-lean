import Panini.Whole.KharReport
import Panini.Whole.Capacity

/-!
# A smallest set of tests for the complete output lists
-/

namespace Panini.Whole.Khar

def ten : List Behavior :=
  [Overlap.neither,.cluster,.hiss,.bothCluster,.bothHiss].flatMap fun c =>
    [⟨c,false⟩,⟨c,true⟩]

theorem classes :
    ten.length = 10 ∧ ten.Nodup ∧
    (∀ p, ∃ s ∈ ten, Equivalent p (representative s)) ∧
    (∀ s t : Behavior, Equivalent (representative s) (representative t) ↔ s = t) := by
  refine ⟨rfl,by decide,?_,?_⟩
  · intro p
    refine ⟨behavior p,?_,by rw [equivalence,realized]⟩
    obtain ⟨v,f⟩ := behavior p
    cases v <;> cases f <;> decide
  · intro s t
    rw [equivalence,realized,realized]

def pair : Probe → Behavior × Behavior
  | .cluster => (⟨.hiss,false⟩,⟨.bothHiss,false⟩)
  | .hiss => (⟨.cluster,false⟩,⟨.bothCluster,false⟩)
  | .both => (⟨.bothCluster,false⟩,⟨.bothHiss,false⟩)
  | _ => (⟨.neither,false⟩,⟨.neither,true⟩)

theorem isolated (u : Probe) (a : u ∈ panels) (v : Probe) :
    report (pair u).1 v = report (pair u).2 v ↔ v ≠ u := by
  cases u <;> cases v <;> first | decide | contradiction

def Sufficient (xs : List Window) :=
  ∀ p q : Rank, (∀ i ∈ xs, (grammar p).outputs i = (grammar q).outputs i) → Equivalent p q

theorem necessary (xs : List Window) :
    Sufficient xs ↔ panels ⊆ xs.map question := by
  constructor
  · intro f u hu
    apply Classical.byContradiction
    intro miss
    let p := representative (pair u).1
    let q := representative (pair u).2
    have h : Equivalent p q := by
      apply f
      intro i k
      simp only [tests,p,q,realized,isolated u hu]
      exact fun e => miss (List.mem_map.mpr ⟨i,k,e⟩)
    have b := h (witness u)
    simp only [tests,p,q,realized,tested,isolated u hu] at b
    exact b rfl
  · intro h p q e
    rw [equivalence,← different,summary,summary,List.map_inj_left]
    intro u k
    obtain ⟨i,v,rfl⟩ := List.mem_map.mp (h k)
    exact (tests ..).mp (e i v)

theorem four :
    Sufficient (panels.map witness) ∧ (panels.map witness).length = 4 ∧
      ∀ xs, Sufficient xs → 4 ≤ xs.length := by
  refine ⟨?_,rfl,?_⟩
  · rw [necessary]
    exact fun u a => List.mem_map.mpr ⟨_,List.mem_map_of_mem a,tested u⟩
  · intro xs h
    have j := Capacity.bound_by_cover (l := panels) (by decide) _ ((necessary xs).mp h)
    rw [List.length_map] at j
    exact j

end Panini.Whole.Khar
