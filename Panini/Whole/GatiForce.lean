import Panini.Whole.GatiSite

/-!
# Resolving overlapping gati triggers

A voluntary application can be withheld. Withholding every gati
requires that each applicable route allow withholding. The absence
of a positive route is treated as no designation from this family.
The force of the prādi and karmapravacanīya labels is resolved in
a separate step.
-/

namespace Panini.Whole.Gati
open Batch Certified.Particles

def positive (x : Site) (r : Rule) := Holds r (issue (request x) true)
def negative (x : Site) (r : Rule) := Holds r (issue (request x) false)
def On (x : Site) := (∃ r, positive x r) ∨ Change x
def Off (x : Site) := ∀ r, positive x r → negative x r

def applies (x : Site) := !(sources (request x) true).isEmpty || newState x

def free (x : Site) :=
  (sources (request x) true).all (sources (request x) false).contains

theorem on_iff (x : Site) : applies x = true ↔ On x := by
  simp only [applies,Bool.or_eq_true,Bool.not_eq_true',Particles.any_mem,sources_iff,
    optional,On,positive]

theorem off_iff (x : Site) : free x = true ↔ Off x := by
  simp [free,List.all_eq_true,sources_iff,Off,positive,negative]

theorem absent {x : Site} (h : ¬On x) : Off x :=
  fun r v => False.elim (h (.inl ⟨r,v⟩))

theorem attached_at {x : Site} (h : On x) : x.action.node ∈ x.word.related := by
  rcases h with ⟨r,j⟩|k
  · change (request x).action.node ∈ (request x).related
    rw [List.mem_iff_append]
    exact connected j
  · exact k.1

theorem only_kr {x : Site} (p : On x) (q : Off x) : x.action.root = .krn := by
  rcases p with ⟨r,j⟩|k
  · exact (relaxed (q r j)).2
  · exact k.2.1

end Panini.Whole.Gati
