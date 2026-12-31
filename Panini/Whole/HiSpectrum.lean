import Panini.Whole.HiAlter

namespace Panini.Whole.CausalHi
open Batch Certified SentenceAccent Repetition.Finite
open B183 (Contour Tone nighata)

def Spectrum (n m : Nat) :=
  m + 1 = 2 ^ n ∨ ∃ j < n, m = 2 ^ j

theorem possible {w : Word} {xs : List Site} (a : Eligible w xs) :
    Spectrum xs.length (count w xs) := by
  by_cases b : false ∈ bits xs
  · have p : (bits xs).count true ≤ (bits xs).length := List.count_le_length
    have e : (bits xs).count true ≠ (bits xs).length := by
      intro u
      have d := List.count_eq_length.mp u false b
      contradiction
    have h : (bits xs).length = xs.length := List.length_map _
    exact .inr ⟨(bits xs).count true,by omega,by simpa [b] using formula a⟩
  · exact .inl (full a b)

theorem power {c : Context} {ts : List Term} (a : Series ts)
    (u : ∀ x ∈ sites c ts, Flexible x) (j : Nat) (k : j < ts.length) :
    count hi (sites c (retune j ts)) = 2 ^ j := by
  have p := (domain c ts).mpr a
  have h := formula ((same_test hi _ j).mpr p)
  have l : (sites c ts).length = ts.length := size ..
  rw [variable_bits _ j ((flexible p).mpr u),l,Nat.min_eq_left (Nat.le_of_lt k)] at h
  have b : ts.length - j ≠ 0 := by omega
  rw [fixed_span]
  simpa [b,List.mem_replicate,List.count_append,List.count_replicate] using h

/-- For a fixed fully flexible analysis the upper bound and every
smaller admissible power of two can be witnessed by changing only
the input contours of a suffix of the original list of verbs. -/
theorem spectrum (c : Context) (ts : List Term) (a : Series ts)
    (u : ∀ x ∈ sites c ts, Flexible x) (m : Nat) :
    (∃ j ≤ ts.length, count hi (sites c (retune j ts)) = m) ↔ Spectrum ts.length m := by
  constructor
  · rintro ⟨j,_,rfl⟩
    rw [fixed_span]
    have p := possible ((same_test hi _ j).mpr ((domain c ts).mpr a))
    have e : (amend j (sites c ts)).length = ts.length := by
      rw [← fixed_span,sites,size,(fixed_words ts j).2.1]
    rwa [e] at p
  · rintro (e|⟨j,k,rfl⟩)
    · have d := (gap_bound c a).1.mpr u
      exact ⟨ts.length,Nat.le_refl _,by rw [retained _ _ (Nat.le_refl _)]; omega⟩
    · exact ⟨j,Nat.le_of_lt k,power a u j k⟩

end Panini.Whole.CausalHi
