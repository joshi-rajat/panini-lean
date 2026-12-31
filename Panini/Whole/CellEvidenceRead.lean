import Panini.Whole.CellEvidencePairs

/-!
# A known headword with unknown number

Ask for case-number cells, not just suffix strings. The independent
criterion quantifies over possible populations and full derivations.
The procedure need not bound the population or enumerate it.
-/

namespace Panini.Whole.CellEvidence
open Batch Grammar Nouns
open B063 (Case Count)
open Paradigm (Cell)

def read (g : Ground) (e : Entry) (w : String) := readings plan g e w

def Derives (g : Ground) (e : Entry) (w : String) (z : Cell) :=
  ∃ k x h, ((z,x,h),w) ∈ (grammar plan false).run ⟨g,e,k⟩

def supply : Count → Nat
  | .sg => 1
  | .du => 2
  | .pl => 3

theorem supplies (n : Count) : Nominal.Numbered (supply n) n := by
  cases n <;> simp [Nominal.Numbered,supply]

-- connects: Panini.Whole.CellEvidenceGate | Panini.Whole.Context | exact | Recover every possible case and number of a known headword without bounding the number of individuals.
theorem exact (g : Ground) (e : Entry) (w : String) (z : Cell) :
    z ∈ read g e w ↔ Derives g e w z := by
  rcases z with ⟨c,n⟩
  unfold Derives
  simp only [recovered,read,read_iff]
  exact ⟨fun h => ⟨_,supplies n,h⟩,fun ⟨_,_,k⟩ => k⟩

theorem smaller (g : Ground) (e : Entry) (w : String) :
    read g e w =
      (limit (group g) (analyze e w)).filter (fun z => (rows g z.2).contains z.1) := by
  unfold read readings limit
  rw [List.filter_filter]
  apply List.filter_congr
  intro z _
  have d : plan.rows g (Roles.nominalCount z.2) = rows g z.2 := rfl
  rw [Bool.eq_iff_iff]
  simp only [d,List.contains_iff_mem,row,Bool.and_eq_true]
  exact ⟨fun h => ⟨h,applies g _ _ h⟩,And.left⟩

-- connects: Panini.Whole.CellEvidenceRange | Panini.Whole.CellEvidencePairs | four | The context rules exclude every ambiguity except for four possible pairs of cells.
theorem four (g : Ground) (e : Entry) (w : String) :
    classified (read g e w) = true := by
  rw [smaller]
  exact narrower _ _ (possible ..)

theorem bound (g : Ground) (e : Entry) (w : String) :
    (read g e w).length ≤ 2 ∧ (read g e w).Nodup := by
  have t := four g e w
  generalize read g e w = l at *
  rcases l with _|⟨a,_|⟨b,_|⟨c,l⟩⟩⟩
  · simp
  · simp
  · have d : ∀ p ∈ collisions, p.1 ≠ p.2 := by decide
    have m : (a,b) ∈ collisions := List.contains_iff_mem.mp t
    have n : a ≠ b := d _ m
    simp [n]
  · contradiction

theorem two (g : Ground) (e : Entry) (w : String) (a b : Cell)
    (h : read g e w = [a,b]) : (a,b) ∈ collisions := by
  have t := four g e w
  rw [h] at t
  exact List.contains_iff_mem.mp t

end Panini.Whole.CellEvidence
