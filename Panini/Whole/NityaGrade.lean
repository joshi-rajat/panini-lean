import Panini.Whole.NityaMarkers

/-!
# The finite suffix list

Bare repetition and comparison are distinct requests. Failing a
comparison does not silently supply an unqualified repetition.
-/

namespace Panini.Whole.Nitya
open Batch Certified
open B112 (Degree)

def degrees (s : Scale) :=
  [Degree.tarap,.tamap,.iyasun,.isthan].filter (available s)

theorem filtered (s : Scale) :
    degrees s = if s.standard < s.rank then [selected s.frame] else [] := by
  have e (d : Degree) : available s d = decide (s.standard < s.rank ∧ d = selected s.frame) :=
    Bool.eq_iff_iff.mpr (by simp only [allowed,decide_eq_true_eq])
  obtain ⟨r,m,f⟩ := s
  cases f <;> by_cases h : m < r <;> simp [degrees,e,selected,h]

def grade : Option Scale → List (List String)
  | none => [[]]
  | some s => (degrees s).map fun d => [text d]

def Above : Option Scale → Prop
  | none => True
  | some s => s.standard < s.rank

def outer : Option Scale → List String
  | none => []
  | some s => [written s.frame]

theorem ready (q : Option Scale) (d : List String) :
    d ∈ grade q ↔ Above q ∧ d = outer q := by
  cases q with
  | none => simp [grade,Above,outer]
  | some s =>
    have e : text (selected s.frame) = written s.frame := by cases s.frame <;> rfl
    rw [grade,filtered]
    split <;> simp_all [Above,outer] <;> omega

theorem graded (s : Scale) {d : Degree} (h : d ∈ degrees s) :
    Survives d ∧ PrefixMeanings.longSpec (long d .action) ∧
    admissible (left d) (before d) (before d) ∧
    Interpretation.adverb (layers d ++ [.taddhita ⟨5,4,11⟩]) ∧
    text d = written s.frame := by
  have k := (List.mem_filter.mp h).2
  have e := ((allowed ..).mp k).2
  simp only [available,Bool.and_eq_true] at k
  obtain ⟨⟨⟨⟨_,g⟩,l⟩,m⟩,v⟩ := k
  refine ⟨survives g,(PrefixMeanings.exactLong.iff_spec _).mp l,(deleted ..).1.mp m,
    (Interpretation.exactIndeclinable.iff_spec _).mp v,?_⟩
  rw [e]; cases s.frame <;> rfl

end Panini.Whole.Nitya
