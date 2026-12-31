import Panini.Whole.NearInverse

/-!
# What does a repeated proximity phrase identify?

Compare inputs with the same nominal entry and count. The choice
of adverb is recoverable. Its temporal or spatial interpretation
need not be. The two separate reasons for preserving the second a
of adhas also leave no distinction in the displayed text.
-/

namespace Panini.Whole.Near
open Batch Certified
open Repetition (Form Nearness)

def SharedMode (m n : Manner) (h : Head) := h = .adhas → (Holds m ↔ Holds n)

theorem same_modes (h : Head) (m n : Manner) :
    modes m h = modes n h ↔ SharedMode m n h := by
  cases h <;> simp [modes,SharedMode,← unmerged_iff]
  cases unmerged m <;> cases unmerged n <;> decide

theorem overlap {v m n h k} (a : v ∈ modes m h) (b : v ∈ modes n k) :
    h = k ∧ SharedMode m n h := by
  obtain rfl := (source a).symm.trans (source b)
  refine ⟨rfl,?_⟩
  rw [← same_modes]
  cases h <;> simp [modes] at a b ⊢
  exact a.symm.trans b

def Common (s t : Bool) (x y : Context) :=
  ∃ w, w ∈ (grammar s).outputs x ∧ w ∈ (grammar t).outputs y

theorem same_head {s t x y} {h k}
    (a : Licensed x.particle h) (b : Licensed y.particle k) (u : Common s t x y) :
    h = k ∧ SharedMode x.manner y.manner h := by
  obtain ⟨w,f,g⟩ := u
  obtain ⟨⟨q,_⟩,p,rfl⟩ := List.mem_map.mp f
  obtain ⟨⟨r,_⟩,d,j⟩ := List.mem_map.mp g
  dsimp only at j
  subst_vars
  have m := (exact ..).mp p
  have n := (exact ..).mp d
  obtain ⟨_,e,_⟩ := collision p d
  have l := m.2.2.2.2.2.1
  rw [e] at l
  rw [unique a m.1,unique b n.1]
  exact overlap l n.2.2.2.2.2.1

theorem transport {s t x y h}
    (a : Licensed x.particle h) (b : Licensed y.particle h)
    (u : SharedMode x.manner y.manner h)
    (j : x.supplement = y.supplement) (e : x.noun = y.noun) (n : x.count = y.count) :
    (grammar s).outputs x ⊆ (grammar t).outputs y := by
  intro z f
  obtain ⟨k,v,w,c,r,g,p,l,o⟩ := (language ..).mp f
  obtain rfl := unique a c
  rw [(same_modes ..).mpr u] at l
  rw [Nouns.reverse,Context.ask,e,n] at g
  exact (language ..).mpr ⟨_,v,w,b,j ▸ r,(Nouns.reverse ..).mpr g,p,l,o⟩

theorem distinguish (s t : Bool) (x y : Context) (h k : Head)
    (a : Licensed x.particle h) (b : Licensed y.particle k) (v : Valid x)
    (j : x.supplement = y.supplement) (e : x.noun = y.noun) (n : x.count = y.count) :
    Common s t x y ↔ h = k ∧ SharedMode x.manner y.manner h := by
  refine ⟨same_head a b,?_⟩
  rintro ⟨rfl,f⟩
  obtain ⟨q,w,d⟩ := ((grammar s).progress x).mp v
  have p := ((grammar s).realizes ..).mpr ⟨q,d⟩
  exact ⟨w,p,transport a b f j e n p⟩

end Panini.Whole.Near
