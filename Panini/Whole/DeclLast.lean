import Panini.Whole.DeclBound

/-!
# Two digit patterns force final e

No 0 and at most one 1 in a packed reading leave just three possible
last endings. Of these, āda and ābhyāma both require at least two 2s,
even if a second reading is allowed to choose a different cut. Thus the
same spelling bearing a second code with only one 2 must end in e.
The argument works on the relaxed packing relation of DeclBound.
-/

namespace Panini.Whole.DeclLast
open Batch Grammar Certified
open B063 (Count)
open Paradigm (Gender)
open CaseAssignment (Role)
open DeclBound (Packed Digits)
open DeclDigits (Allowed code)
open DeclChunk (Tag)

private def overlap (xs ys : List Char) := xs.isSuffixOf ys || ys.isSuffixOf xs

private theorem shared {xs ys cs : List Char} (a : xs <:+ cs) (b : ys <:+ cs) :
    overlap xs ys = true := by
  simpa only [overlap,Bool.or_eq_true,List.isSuffixOf_iff_suffix] using
    List.suffix_or_suffix_of_suffix a b

private abbrev Tests (z : Tag) (s : String) :=
  ((code z s).count 0 = 0 → (code z s).count 1 ≤ 1 →
    s = "e" ∨ s = "āda" ∨ s = "ābhyāma") ∧
  ((code z s).count 2 ≤ 1 →
    overlap s.data "āda".data = false ∧ overlap s.data "ābhyāma".data = false) ∧
  (overlap s.data ['e'] = true → s = "e")

private theorem finite (live : Bool) (g : Gender) (r : Role) (n : Count) :
    ∀ s ∈ DeclCode.core live g (DeclParty.row r) n, Tests ⟨"",g,r,n⟩ s := by
  cases live <;> cases g <;> cases r <;> cases n <;> decide +kernel

private theorem tests {z : Tag} {s : String} (h : Allowed z s) : Tests z s := by
  obtain ⟨live,h⟩ := h
  exact finite live z.gender z.role z.num s h

theorem last_e {z : Tag} {s : String} {p q : List Char}
    (h : Allowed z s) (e : p ++ s.data = q ++ ['e']) :
    s = "e" ∧ (code z s).length = 1 := by
  have a : s.data <:+ q ++ ['e'] := ⟨p,e⟩
  have b := (tests h).2.2 (shared a (List.suffix_append q ['e']))
  exact ⟨b,by rw [DeclDigits.length h,b]; rfl⟩

private theorem terminal {cs : List Char} {ds : Digits}
    (a : ∃ zs, Packed zs cs ds) (ne : ds ≠ []) :
    ∃ z s, Allowed z s ∧ s.data <:+ cs ∧ code z s <:+ ds := by
  obtain ⟨zs,h⟩ := a
  cases h with
  | nil => contradiction
  | snoc _ h => exact ⟨_,_,h,List.suffix_append _ _,List.suffix_append _ _⟩

/-- The two readings need not agree in their tags, cuts or retroflexion flags. -/
theorem last {cs : List Char} {n : Nat}
    (a : ∃ zs, Packed zs cs (List.replicate (n+1) 2 ++ [1]))
    (b : ∃ zs, Packed zs cs (2 :: (List.replicate n 0 ++ [1]))) :
    ∃ p, cs = p ++ ['e'] := by
  obtain ⟨z,s,h,c,d⟩ := terminal a (by simp)
  obtain ⟨w,t,j,u,v⟩ := terminal b (by simp)
  have h₀ : (code z s).count 0 = 0 := by
    simpa [List.count_replicate] using d.count_le 0
  have h₁ : (code z s).count 1 ≤ 1 := by
    simpa [List.count_replicate] using d.count_le 1
  have h₂ : (code w t).count 2 ≤ 1 := by
    simpa [List.count_replicate] using v.count_le 2
  obtain ⟨short,long⟩ := (tests j).2.1 h₂
  rcases (tests h).1 h₀ h₁ with rfl|rfl|rfl
  · obtain ⟨p,e⟩ := c
    exact ⟨p,e.symm⟩
  · exact (Bool.noConfusion (short.symm.trans (shared u c)))
  · exact (Bool.noConfusion (long.symm.trans (shared u c)))

end Panini.Whole.DeclLast
