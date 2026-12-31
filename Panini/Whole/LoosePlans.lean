import Panini.Whole.LooseSchedule

/-!
# Inverting the grammar even when the number of prior acts is unknown

The finite list stores a double for each nonempty tail of episodes.
Each of those doubles stands for any number at least two. Multiplicity
can change independently in different blocks.
-/

namespace Panini.Whole.Loose
open Bhuj
open Group (Part part flatten expand)

theorem timed_iff (w : String) (ps : List Part) (cs : List Choice) :
    read (timed ps) w = some cs ↔ Letters w ps cs := by
  rw [reader,Bhuj.exact]
  constructor
  · intro h
    exact ⟨_,(realizing ps).1,(Bhuj.exact ..).mpr h⟩
  · rintro ⟨r,m,k⟩
    exact transfer (congrArg core (m.trans (realizing ps).1.symm)) (realizing _).2
      ((Bhuj.exact ..).mp k)

theorem same {ps qs : List Part} (k : core ps = core qs) (w : String) (cs : List Choice) :
    Letters w ps cs ↔ Letters w qs cs := by
  have e : outline (timed ps).blocks = outline (timed qs).blocks := by
    rw [outline,outline,(realizing ps).1,(realizing qs).1,k]
  rw [← timed_iff,← timed_iff,reader,reader,Bhuj.exact,Bhuj.exact]
  exact ⟨transfer e (realizing _).2,transfer e.symm (realizing _).2⟩

abbrev Plan := List Part × List Choice

def plans (w : String) : List Plan :=
  (Group.split (roots w)).filterMap fun ps =>
    (read (timed ps) w).map fun cs => (ps,cs)

theorem members (w : String) (ps : List Part) (cs : List Choice) :
    (ps,cs) ∈ plans w ↔ Group.Short ps ∧ Letters w ps cs := by
  rw [plans,List.mem_filterMap]
  constructor
  · rintro ⟨l,h,g⟩
    obtain ⟨ds,e,p⟩ := Option.map_eq_some.mp g
    cases p
    exact ⟨((Group.lists ..).mp h).2,(timed_iff ..).mp e⟩
  · rintro ⟨h,k⟩
    have r := recover_roots k
    rw [(fixed ps).mpr h] at r
    exact ⟨ps,(Group.lists ..).mpr ⟨r.symm,h⟩,by rw [(timed_iff ..).mpr k]; rfl⟩

theorem exact (w : String) (ps : List Part) (cs : List Choice) :
    (core ps,cs) ∈ plans w ↔ Letters w ps cs := by
  rw [members,and_iff_right (bounded _)]
  exact same (idem ps) _ _

theorem faithful (w : String) : ((plans w).map Prod.fst).Nodup := by
  have u : (plans w).map Prod.fst =
      (Group.split (roots w)).filter (fun ps => (read (timed ps) w).isSome) := by
    unfold plans
    induction Group.split (roots w) with
    | nil => rfl
    | cons p ps ih => cases h : read (timed p) w <;> simp [h,ih]
  rw [u]
  exact List.Pairwise.filter _ (Group.distinct _)

theorem chosen (w : String) (ps : List Part) (cs ds : List Choice)
    (h : Letters w ps cs) (k : Letters w ps ds) : cs = ds := by
  rw [← timed_iff] at h k
  exact Option.some.inj (h.symm.trans k)

end Panini.Whole.Loose
