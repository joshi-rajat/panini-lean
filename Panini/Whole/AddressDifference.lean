import Panini.Whole.AddressQuick

/-!
# When optional visibility is audible

Measure ambiguity for one fixed underlying reading. The ability to
recover two different sound strings from one spelling is a separate
issue. Only normalized earlier words enter the two tests for ām.
-/

namespace Panini.Whole.Calls
open Batch Certified SentenceAccent Repetition.Finite
open B183 (Contour nighata)

def Starts (ws : List Word) :=
  ∃ a rest, ws = a :: rest ∧ a.key = "ām" ∧ a.kind = .nipata

def Sensitive (s : Scene) :=
  s.opening = .internal ∧
  (bare s.left = [] ∨ (s.away = true ∧ ¬ (Starts (bare s.left) ↔ Answer (bare s.left))))

theorem sensitive_iff (s : Scene) (t : Description) (a : t.word.vocative = true) :
    change s t false ≠ change s t true ↔ Sensitive s := by
  have g : Answer (t.word :: bare s.left) ↔ Starts (bare s.left) := answer ..
  rw [Ne,Bool.eq_iff_iff]
  change ¬ (lower s t (bare s.left) = true ↔
    lower s t (t.word :: bare s.left) = true) ↔ _
  rw [lower_iff s t _ a,lower_iff s t _ a,Falls,Falls,g,Sensitive]
  by_cases m : s.opening = .internal
  · by_cases h : bare s.left = []
    · simp [h,m,Starts]
    · cases s.away <;> simp [h,m,iff_comm]
      by_cases u : Answer (bare s.left) <;> simp [u]
  · simp [m]

def Ambiguous (s : Scene) (t : Description) :=
  ∃ p q, Yields s t p ∧ Yields s t q ∧ p ≠ q

theorem candidates (s : Scene) (t : Description) (p : Contour)
    (a : t.word.vocative = true) :
    Yields s t p ↔
      ((possibilities t s.left).1 = true ∧ p = pitch s (change s t false)) ∨
      ((possibilities t s.left).2 = true ∧ p = pitch s (change s t true)) := by
  rw [← prediction _ _ _ a,predict,List.mem_map]
  constructor
  · rintro ⟨b,g,rfl⟩
    cases b
    · exact .inl ⟨(List.mem_filter.mp g).2,rfl⟩
    · exact .inr ⟨(List.mem_filter.mp g).2,rfl⟩
  · rintro (⟨j,rfl⟩|⟨j,rfl⟩)
    · exact ⟨false,List.mem_filter.mpr ⟨by simp,j⟩,rfl⟩
    · exact ⟨true,List.mem_filter.mpr ⟨by simp,j⟩,rfl⟩

theorem distinguish (s : Scene) (t : Description) (a : t.word.vocative = true) :
    Ambiguous s t ↔
      ((possibilities t s.left).1 = true ∧ 1 < (paths t true s.left).length) ∧
      Sensitive s := by
  rw [← two_iff,← sensitive_iff s t a,Ambiguous]
  simp only [candidates s t _ a]
  constructor
  · rintro ⟨_,_,(⟨h,rfl⟩|⟨h,rfl⟩),(⟨j,rfl⟩|⟨j,rfl⟩),k⟩
    · exact False.elim (k rfl)
    · exact ⟨⟨h,j⟩,mt (audible ..).mpr k⟩
    · exact ⟨⟨j,h⟩,mt (audible ..).mpr k.symm⟩
    · exact False.elim (k rfl)
  · rintro ⟨⟨h,j⟩,k⟩
    exact ⟨_,_,.inl ⟨h,rfl⟩,.inr ⟨j,rfl⟩,mt (audible ..).mp k⟩


theorem unique_word {x : Address.Input} {h j : Address.History} {w u : String}
    (p : Address.All x h w) (q : Address.All x j u) : h = j ∧ w = u := by
  obtain ⟨b,n,⟨l,c,_⟩,rfl,rfl⟩ := p
  obtain ⟨d,m,⟨r,e,_⟩,rfl,rfl⟩ := q
  obtain rfl := Option.some.inj (l.1.symm.trans r.1)
  obtain rfl := Option.some.inj (((Nominal.column ..).mpr c).symm.trans
    ((Nominal.column ..).mpr e))
  exact ⟨rfl,rfl⟩

theorem heard (s : Scene) {h : Address.History} {w : String}
    (u : (h,w) ∈ Address.run s.noun) (p : Contour) :
    (w,p) ∈ grammar.outputs s ↔ Yields s (focus s h w) p := by
  rw [Pass.realizes,identity (s := s) u]
  have e := (Address.complete ..).mp u
  constructor
  · rintro ⟨⟨j,vs⟩,k,v,r⟩
    obtain ⟨rfl,_⟩ := unique_word e k
    exact ⟨vs,v,r⟩
  · rintro ⟨vs,v,r⟩
    exact ⟨(h,vs),e,v,r⟩

-- connects: Panini.Whole.AddressSentence | Panini.Whole.AddressShape | contrast | Determine exactly when optional visibility changes the pitch of the same derived form.
theorem contrast (s : Scene) {h : Address.History} {w : String}
    (u : (h,w) ∈ Address.run s.noun) :
    (∃ p q, (w,p) ∈ grammar.outputs s ∧ (w,q) ∈ grammar.outputs s ∧ p ≠ q) ↔
    ((possibilities (focus s h w) s.left).1 = true ∧
      1 < (paths (focus s h w) true s.left).length) ∧ Sensitive s := by
  have j : (focus s h w).word.vocative = true := by rw [identity (s := s) u]; rfl
  simp only [heard s u]
  exact distinguish s _ j

end Panini.Whole.Calls
