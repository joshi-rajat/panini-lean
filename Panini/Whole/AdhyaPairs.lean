import Panini.Whole.AdhyaVocabulary

/-!
# Local consistency on the targets with a fixed contour

Can pairwise checks miss a failure of common comparison? With
a fixed vowel count, at most two levels can fit. If there is a
failure, two targets suffice to witness it. The other obligations
of the command remain in force throughout.
-/

namespace Panini.Whole.Adhya
open Batch
open Nitya (Level)

def Background (x : Input) :=
  Naya.Eligible x.command ∧ Listed x.lexicon x.quality ∧ Patients x ∧
  Vipsa.Covers x.scene (key x)

def Align (x : Input) (l : Level) := x.tones.length = count x.quality l

def Pairwise (x : Input) :=
  ∀ i ∈ x.scene.targets, ∀ j ∈ x.scene.targets,
    ∃ l, Align x l ∧ Supports x i l ∧ Supports x j l

def Any (x : Input) (a : Bool) := ∃ w, w ∈ (grammar a).outputs x

theorem enabled (x : Input) (a : Bool) :
    Any x a ↔ Background x ∧ ∃ l, Align x l ∧ Common x l := by
  constructor
  · rintro ⟨w,k⟩
    obtain ⟨l,_,_,⟨⟨f,g,h,j,c⟩,b,_⟩,_⟩ := (outputs ..).mp k
    exact ⟨⟨b,f,h,j⟩,l,c,g⟩
  · rintro ⟨⟨b,f,h,j⟩,l,c,g⟩
    have z : (grammar a).accepts x := ⟨b,l,f,g,h,j,c⟩
    obtain ⟨t,w,d⟩ := ((grammar a).progress x).mp z
    exact ⟨w,((grammar a).realizes x w).mpr ⟨t,d⟩⟩

theorem missing (x : Input) (l : Level) (h : ¬Common x l) :
    ∃ i ∈ x.scene.targets, ¬Supports x i l := by
  simp only [Common,Classical.not_forall,Classical.not_imp] at h
  obtain ⟨i,k,z⟩ := h
  exact ⟨i,k,z⟩

theorem confined (x : Input) :
    ∃ a b, ∀ l, Align x l → l = a ∨ l = b := by
  by_cases h : Align x .bare
  · refine ⟨.bare,.bare,fun l k => ?_⟩
    have j := (show x.tones.length = count x.quality .bare from h).symm.trans k
    cases l <;> cases e : x.quality <;> simp [e,count] at j ⊢
  · exact ⟨.more,.most,by intro l k; cases l <;> simp_all⟩

theorem two_targets (x : Input) (a : Bool) :
    Any x a ↔ Background x ∧ Pairwise x := by
  rw [enabled]
  refine and_congr_right fun h => ?_
  constructor
  · rintro ⟨l,j,k⟩ i u m v
    exact ⟨l,j,k i u,k m v⟩
  · intro f
    obtain ⟨_,⟨w,z,_⟩,_⟩ := h.2.2.2
    obtain ⟨p,q,d⟩ := confined x
    have absent (l : Level) (j : ¬(Align x l ∧ Common x l)) :
        ∃ i ∈ x.scene.targets, ¬(Align x l ∧ Supports x i l) := by
      by_cases k : Align x l
      · obtain ⟨i,m,y⟩ := missing x l (fun g => j ⟨k,g⟩)
        exact ⟨i,m,fun t => y t.2⟩
      · exact ⟨w,z,fun t => k t.1⟩
    by_cases m : Align x p ∧ Common x p
    · exact ⟨_,m⟩
    by_cases n : Align x q ∧ Common x q
    · exact ⟨_,n⟩
    obtain ⟨i,u,r⟩ := absent p m
    obtain ⟨j,v,s⟩ := absent q n
    obtain ⟨l,b,c,e⟩ := f i u j v
    rcases d l b with rfl|rfl
    · exact (r ⟨b,c⟩).elim
    · exact (s ⟨b,e⟩).elim

end Panini.Whole.Adhya
