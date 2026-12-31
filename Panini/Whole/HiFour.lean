import Panini.Whole.HiSpectrum
import Panini.Whole.HiExamples

namespace Panini.Whole.CausalHi
open Batch Certified SentenceAccent Repetition.Finite
open B183 (Contour Tone nighata)

namespace Tests

def four := exampleTerms ++ exampleTerms

theorem spectrum_four (m : Nat) :
    (∃ j ≤ four.length, count hi (sites context (retune j four)) = m) ↔
    m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 8 ∨ m = 15 := by
  have a : Series four := (live context four).mp (by change 0 < 15; decide)
  have p : count hi (sites context four) + 1 = 2 ^ four.length := by rfl
  rw [spectrum context four a ((gap_bound context a).1.mp p)]
  change Spectrum 4 m ↔ _
  constructor
  · rintro (e|⟨j,k,rfl⟩)
    · omega
    · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases this with rfl|rfl|rfl|rfl <;> decide
  · rintro (rfl|rfl|rfl|rfl|rfl)
    · exact .inr ⟨0,by decide,rfl⟩
    · exact .inr ⟨1,by decide,rfl⟩
    · exact .inr ⟨2,by decide,rfl⟩
    · exact .inr ⟨3,by decide,rfl⟩
    · exact .inl rfl

end Tests

end Panini.Whole.CausalHi
