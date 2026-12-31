import Panini.Whole.LooseLength

/-!
# A repeated visible root is necessary for an expandable group

When the roots alternate, no run can have two members. Conversely
if the visible roots do allow a pair, at least one grouping can
use a double. This statement is first about the root list only.
-/

namespace Panini.Whole.Loose
open Bhuj
open Group (Part part flatten expand)

def solos (as : List Act) := as.map fun a => Part.mk a 0

theorem units (as : List Act) : solos as ∈ Group.split as ∧ Once (solos as) := by
  rw [Group.lists]
  induction as with
  | nil => simp [Group.Short,solos,flatten,Once]
  | cons a as ih =>
    change (a :: flatten (solos as) = a :: as ∧ _) ∧ _
    exact ⟨⟨congrArg _ ih.1.1,List.forall_mem_cons.mpr ⟨Nat.zero_le _,ih.1.2⟩⟩,
      (single ..).mpr ⟨rfl,ih.2⟩⟩

theorem only (ps : List Part) (h : Once ps) : ps = solos (flatten ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a,n⟩ := p
    rw [single] at h
    have e : n = 0 := h.1
    subst n
    exact congrArg (Part.mk a 0 :: ·) (ih h.2)

theorem pairing (as : List Act) :
    Group.Alternating as ↔ ∀ ps ∈ Group.split as, Once ps := by
  rw [← Group.minimum,← (Group.number as).2.2,List.length_eq_one_iff]
  constructor
  · rintro ⟨ps,h⟩ qs m
    have k := (units as).1
    rw [h,List.mem_singleton] at k m
    exact m.symm ▸ k ▸ (units as).2
  · intro f
    have k := (units as).1
    have g : ∀ ps ∈ Group.split as, ps = solos as := by
      intro ps m
      rw [only _ (f ps m),((Group.lists ..).mp m).1]
    have d := Group.distinct as
    cases e : Group.split as with
    | nil => rw [e] at k; contradiction
    | cons p l =>
      rw [e] at d g
      cases l with
      | nil => exact ⟨_,rfl⟩
      | cons q l =>
        have y := (g p (.head _)).trans (g q (.tail _ (.head _))).symm
        exact ((List.nodup_cons.mp d).1 (by simp [y])).elim

end Panini.Whole.Loose
