import Panini.Whole.DeclFactor

/-!
# Distinct reports and unique lookup

The report index retains the patient, traveler, interval, controller
and ordered nominal analyses. Equal spellings alone need not imply
equal reports. The interval represents all its possible episode counts.
-/

namespace Panini.Whole.DeclUnique
open Grammar
open Personal (Party)
open DeclRoster (Context)
open DeclFactor (get)
open DeclInfer (Input fill)
open DeclStory (Reading)

theorem ranked (r : Context) (w : String) : (DeclStory.ranked r w).Nodup := by
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp_of_mem ?_ ((DeclRosterRank.distinct r w).filter _)
  rintro ⟨a,xs⟩ ⟨b,ys⟩ m n ne e
  obtain ⟨rfl,eq⟩ := Prod.mk.inj e
  obtain ⟨i,k⟩ := List.mem_iff_getElem?.mp (List.mem_filter.mp m).1
  obtain ⟨j,l⟩ := List.mem_iff_getElem?.mp (List.mem_filter.mp n).1
  rw [← DeclRosterRank.at_index] at k l
  obtain rfl := DeclRosterExact.unique k l eq
  exact ne (Option.some.inj (k.symm.trans l))

variable (q : Input) (b : Bool) (r : Context) (w : String)

theorem preserves (z : Reading) (t : DeclFactor.Row) (h : t ∈ DeclFactor.row q b z) : t.2 = z := by
  obtain ⟨a,_|⟨y,ys⟩⟩ := z
  · contradiction
  simp only [Option.mem_def,DeclFactor.row,Option.ite_none_right_eq_some,Option.some.injEq] at h
  exact congrArg Prod.snd h.2.symm

theorem rows_distinct : (DeclFactor.rows q b r w).Nodup := by
  apply List.pairwise_filterMap.mpr
  refine List.Pairwise.imp ?_ (ranked r w)
  intro z v ne t h u k e
  exact ne ((preserves q b z t h).symm.trans
    ((congrArg Prod.snd e).trans (preserves q b v u k)))

theorem distinct : (DeclInfer.read q b r w).Nodup := by
  rw [DeclFactor.factor]
  apply List.pairwise_flatMap.mpr
  constructor
  · intro z _
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun n e => n (congrArg (fun t => t.2.1.agent) e))
      (List.Nodup.erase _ (DeclFactor.distinct q b))
  · refine List.Pairwise.imp ?_ (rows_distinct q b r w)
    intro z v ne t h u k
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp k
    exact fun eq => ne (congrArg (fun y => (y.1,y.2.2)) eq)

theorem unique {i j : Nat} {z : DeclFactor.Result}
    (h : get q b r w i = some z) (k : get q b r w j = some z) : i = j := by
  rw [DeclFactor.at_index] at h k
  exact List.getElem?_inj (List.getElem?_eq_some_iff.mp h).choose (distinct ..) (h.trans k.symm)

theorem interval {p : Party} {t : TripFord.Report} {z : Reading} {i : Nat}
    (h : get q b r w i = some (p,t,z)) :
    TripFord.counts (fill q p) = t.episodes := by
  rw [DeclFactor.at_index] at h
  have m := (DeclInfer.member ..).mp (List.mem_of_getElem? h)
  exact ((TripFord.reports ..).mp ((DeclStory.member ..).mp m).1).2.1

/-- Neither an alternative interval nor a second index for the same
interpretation can change the multiplicity of a report. -/
-- connects: Panini.Whole.DeclFactor | Panini.Whole.DeclRosterExact | exact | Preserving the recovered identities makes the interval and index unique even if many histories underlie the same report.
theorem exact (p : Party) (i : Gomati.Item) (u n a : Nat) (xs : List DeclLine.Item) :
    DeclStory.History (fill q p) b r w i u n a xs ↔
    ∃ k rg, get q b r w k = some (p,⟨i,u,rg⟩,(a,xs)) ∧ rg.contains n = true ∧
      ∀ j sg, get q b r w j = some (p,⟨i,u,sg⟩,(a,xs)) → j = k ∧ sg = rg := by
  rw [← DeclFactor.exact]
  constructor
  · rintro ⟨k,rg,h,c⟩
    refine ⟨k,rg,h,c,fun j sg d => ?_⟩
    have e : sg = rg := (interval q b r w d).symm.trans (interval q b r w h)
    subst sg
    exact ⟨unique q b r w d h,rfl⟩
  · rintro ⟨k,rg,h,c,_⟩
    exact ⟨k,rg,h,c⟩

end Panini.Whole.DeclUnique
