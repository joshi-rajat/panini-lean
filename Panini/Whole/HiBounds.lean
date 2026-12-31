import Panini.Whole.HiSentence

namespace Panini.Whole.CausalHi
open Batch Certified SentenceAccent Repetition.Finite
open B183 (Contour Tone nighata)

/-!
# A gap in the number of distinct outputs

With n members there can be 2^n - 1 readings. One fixed contour
already brings the count down to at most 2^(n - 1).
-/

def Flexible (x : Site) :=
  (∃ tone ∈ x.verb.contour, tone ≠ Tone.anudatta) ∧
  ¬ Tin.Required x.verb.context.analysis (Tin.actual x.verb) x.verb.contour

theorem meaningful {x : Site} (a : Prepared x) :
    free x = true ↔ Flexible x := by
  rw [status a,Flexible]
  simp [nighata,List.eq_replicate_iff]

theorem flexible {w : Word} {xs : List Site} (a : Eligible w xs) :
    false ∉ bits xs ↔ ∀ x ∈ xs, Flexible x := by
  constructor
  · intro h x e
    exact (meaningful (a.1 x e)).mp (by
      cases k : free x
      · exact (h (k ▸ List.mem_map_of_mem (f := free) e)).elim
      · rfl)
  · intro h e
    obtain ⟨x,b,k⟩ := List.mem_map.mp e
    have t := (meaningful (a.1 x b)).mpr (h x b)
    simp [k] at t

theorem fixed {w : Word} {xs : List Site} (a : Eligible w xs)
    (e : false ∈ bits xs) :
    count w xs ≤ 2 ^ (xs.length - 1) := by
  have r := formula a
  rw [if_pos e,Nat.add_zero] at r
  have t : (bits xs).count true ≠ (bits xs).length := by
    intro k
    have j := List.count_eq_length.mp k false e
    contradiction
  have b : (bits xs).count true ≤ (bits xs).length := List.count_le_length
  have l : (bits xs).length = xs.length := List.length_map free
  rw [r]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem full {w : Word} {xs : List Site} (a : Eligible w xs)
    (e : false ∉ bits xs) :
    count w xs + 1 = 2 ^ xs.length := by
  have k : (bits xs).count true = (bits xs).length := by
    rw [List.count_eq_length]
    rintro (_|_) h
    · contradiction
    · rfl
  have r := formula a
  simpa [e,k,show (bits xs).length = xs.length from List.length_map free] using r

theorem strict (n : Nat) (a : 2 ≤ n) : 2 ^ (n - 1) + 1 < 2 ^ n := by
  have h : 2 ^ 1 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have t : 2 ^ n = 2 ^ (n - 1) * 2 := by rw [← Nat.pow_succ,show (n-1).succ = n by omega]
  omega

theorem gap_bound (c : Context) {ts : List Term} (a : Series ts) :
    (count hi (sites c ts) + 1 = 2 ^ ts.length ↔ ∀ x ∈ sites c ts, Flexible x) ∧
    (count hi (sites c ts) + 1 = 2 ^ ts.length ∨
     count hi (sites c ts) ≤ 2 ^ (ts.length - 1)) := by
  have l : (sites c ts).length = ts.length := size ..
  have e := (domain c ts).mpr a
  rw [← flexible e]
  by_cases z : false ∈ bits (sites c ts)
  · have p := fixed e z
    rw [l] at p
    have h := strict ts.length (multiple a)
    exact ⟨iff_of_false (by omega) (fun k => k z),.inr p⟩
  · have p := full e z
    rw [l] at p
    exact ⟨iff_of_true p z,.inl p⟩

end Panini.Whole.CausalHi
