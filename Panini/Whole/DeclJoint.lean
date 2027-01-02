import Panini.Whole.DeclEquilibria
import Panini.Whole.DeclUnique

/-!
# A single simultaneous assignment for all mentions in a clause

The unranked reader supplies the possible noun phrases. A reading
survives if one global solution witnesses every role at once. Hidden
participants can affect the solution without having their own words.
Two solutions that differ only on hidden participants do not produce
two copies of the same visible analysis.
-/

namespace Panini.Whole.DeclJoint
open DeclOrders (Rank catalog)
open DeclRoster (Context Route items)
open DeclFeedback (State Fixed)
open DeclEquilibria (mask solve solutions)
open DeclCycle (finalRole)
open DeclLine (Item)
open DeclStory (Reading)

variable (x : Rank) (n : Nat) (r : Context) (a : Nat) (xs : List Item) (w : String)

def fits (s : State) := xs.all fun z =>
  finalRole x r.facts a s z.focus.id == some z.role

def accepts := (solve x r.facts a n).any fun ys => fits x r a xs ys.contains

def Joint := ∃ s, Fixed x r.facts a s ∧
  ∀ z ∈ xs, finalRole x r.facts a s z.focus.id = some z.role

theorem accepts_iff : accepts x n r a xs = true ↔ Joint x r a xs := by
  simp only [accepts,List.any_eq_true,solutions,fits,List.all_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨_,⟨s,h,rfl⟩,k⟩
    rw [DeclEquilibria.roles] at k
    exact ⟨s,h,k⟩
  · rintro ⟨s,h,k⟩
    exact ⟨mask r.facts s,⟨s,h,rfl⟩,by rw [DeclEquilibria.roles]; exact k⟩

def read : List Reading :=
  ((DeclRoster.all r w).filter fun z => accepts x n r z.1 (items r z.2)).map
    fun z => (z.1,items r z.2)

-- connects: Panini.Whole.DeclEquilibria | Panini.Whole.DeclRosterExact | exact | Check one solution for all visible roles after inferring a participant sequence and actor.
theorem exact :
    (a,xs) ∈ read x n r w ↔ DeclRosterExact.Valid r a xs w ∧ Joint x r a xs := by
  constructor
  · intro k
    obtain ⟨⟨b,ys⟩,h,e⟩ := List.mem_map.mp k
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨m,t⟩ := List.mem_filter.mp h
    exact ⟨DeclRosterExact.sound m,(accepts_iff ..).mp t⟩
  · rintro ⟨v,h⟩
    obtain ⟨i,ys,m,rfl⟩ := (DeclRosterExact.exact ..).mp v
    rw [DeclRosterRank.at_index] at m
    exact List.mem_map.mpr ⟨(a,ys),List.mem_filter.mpr
      ⟨List.mem_of_getElem? m,(accepts_iff ..).mpr h⟩,rfl⟩

theorem unique : (read x n r w).Nodup := by
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp_of_mem ?_ ((DeclRosterRank.distinct r w).filter _)
  rintro ⟨a,ys⟩ ⟨b,zs⟩ m k ne e
  obtain ⟨rfl,eq⟩ := Prod.mk.inj e
  obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp (List.mem_filter.mp m).1
  obtain ⟨j,l⟩ := List.mem_iff_getElem?.mp (List.mem_filter.mp k).1
  rw [← DeclRosterRank.at_index] at h l
  obtain rfl := DeclRosterExact.unique h l eq
  exact ne (Option.some.inj (h.symm.trans l))

theorem effort (m : Nat) : read x n r w = read x m r w := by
  unfold read
  congr 1
  exact List.filter_congr fun _ _ => Bool.eq_iff_iff.mpr
    ((accepts_iff ..).trans (accepts_iff ..).symm)

theorem standard : Joint catalog r a xs ↔ DeclResolve.Selected r a xs := by
  simp only [Joint,DeclFeedback.unique,exists_eq_left,finalRole,DeclFeedback.original,
    DeclOrders.catalog_eq,DeclResolve.Selected]
  apply forall_congr'
  intro z
  rw [← DeclPriority.comparisons (DeclProfile.proper ..),
    DeclPriority.single_iff (DeclProfile.proper ..)]

-- connects: Panini.Whole.DeclEquilibria | Panini.Whole.DeclResolve | catalog_eq | A single joint solution for the whole analysis gives the existing ranked list under catalog priority.
theorem catalog_eq : read catalog n r w = DeclStory.ranked r w := by
  unfold read DeclStory.ranked
  congr 1
  apply List.filter_congr
  rintro ⟨b,ys⟩ _
  exact Bool.eq_iff_iff.mpr ((accepts_iff ..).trans
    ((standard ..).trans (DeclResolve.retained ..).symm))

end Panini.Whole.DeclJoint
