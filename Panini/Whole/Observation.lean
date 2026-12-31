import Panini.Whole.Contrast
import Panini.Whole.CommandPair

/-!
# Comparing two case procedures by the spellings they produce

Fix the lexical entry and grammatical number. Allow the raw counts,
the boundary evaluation orders, and even the types of the two inputs
to differ. Spellings give information about sets of inflectional rows
after identifying the rows with identical spellings for that entry.
-/

namespace Panini.Whole.Cases.Test
open Batch Nouns Contrast
open B063 (Case Count)
variable {I J : Type} (p : Test I) (q : Test J)

def language (s : Bool) (i : I) (e : Entry) (k : Nat) :=
  (grammar p.plan s).outputs ⟨i,e,k⟩

theorem generated (s : Bool) (i : I) (e : Entry) (k : Nat) (w : String) :
    w ∈ p.language s i e k ↔ ∃ c, p.Realizes s i e k c w := by
  constructor
  · intro h
    obtain ⟨⟨⟨⟨c,n⟩,x,y⟩,_⟩,r,rfl⟩ := List.mem_map.mp h
    exact ⟨c,n,x,y,r⟩
  · rintro ⟨c,n,x,y,h⟩
    exact List.mem_map.mpr ⟨_,h,rfl⟩

theorem fixed (s : Bool) (i : I) (e : Entry) {k : Nat} {n : Count}
    (h : Nominal.Numbered k n) (w : String) :
    w ∈ p.language s i e k ↔
      ∃ c, p.plan.permits i n c ∧ (e,c,n) ∈ Unknown.identify w := by
  simp only [generated,realized_iff,Unknown.identify_iff]
  constructor
  · rintro ⟨c,m,a,b,d⟩
    obtain rfl := Construction.number_unique h a
    exact ⟨c,d,b⟩
  · rintro ⟨c,a,b⟩
    exact ⟨c,n,h,b,a⟩

def Simulates (i : I) (j : J) (b : Kind) (n : Count) :=
  ∀ c, p.plan.permits i n c → ∃ d, q.plan.permits j n d ∧ key b n c = key b n d

theorem replace {e : Entry} {n : Count} {c d : Case} {w : String}
    (a : e.Available) (z : key (kind e) n c = key (kind e) n d)
    (h : (e,c,n) ∈ Unknown.identify w) : (e,d,n) ∈ Unknown.identify w := by
  have i := Lexical.represents n
  have m := (matrix false e _ n a i c (all _) d (all _)).1 z
  have r : w ∈ table false e (Lexical.representative n) c :=
    (Nouns.reverse ..).mpr ⟨n,i,(Unknown.identify_iff ..).mp h⟩
  rw [m] at r
  obtain ⟨n',j,v⟩ := (Nouns.reverse ..).mp r
  obtain rfl := Construction.number_unique i j
  exact (Unknown.identify_iff ..).mpr v

-- connects: Panini.Whole.Contrast | Panini.Whole.CommandPair | subset_iff | Spellings are included exactly when every permitted case has a match in the same group of identical forms.
theorem subset_iff (s t : Bool) (i : I) (j : J) (e : Entry) (a : e.Available)
    {k l : Nat} {n : Count} (f : Nominal.Numbered k n) (g : Nominal.Numbered l n) :
    p.language s i e k ⊆ q.language t j e l ↔ p.Simulates q i j (kind e) n := by
  constructor
  · intro m c r
    obtain ⟨w,h,_⟩ := (Contrast.analyze e n a c c).mpr rfl
    obtain ⟨d,pd,h'⟩ := (q.fixed t j e g w).mp
      (m ((p.fixed s i e f w).mpr ⟨c,r,h⟩))
    exact ⟨d,pd,(Contrast.analyze e n a c d).mp ⟨w,h,h'⟩⟩
  · intro m w hw
    obtain ⟨c,r,h⟩ := (p.fixed s i e f w).mp hw
    obtain ⟨d,u,v⟩ := m c r
    exact (q.fixed t j e g w).mpr ⟨d,u,replace a v h⟩

end Panini.Whole.Cases.Test
