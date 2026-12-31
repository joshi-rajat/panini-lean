import Panini.Whole.KharLog

/-!
# Which positive observations suffice?

A threat to uniqueness may be a competing special breath rule, a
different response to a cluster, or an added option at the sibilant.
-/

namespace Panini.Whole.Khar

inductive Need where
  | breath | cluster | option
  deriving DecidableEq, Repr

def tasks := [Need.breath,.cluster,.option]

def credit (s : Behavior) (t : Test) : Option Need :=
  match t with
  | (.breath,_) => some .breath
  | (.cluster,_) => some .cluster
  | (.both,d) =>
    if s.overlap = .hiss then (if d then none else some .option)
    else if d then some .option else none
  | (.hiss,false) => if s.overlap = .hiss then some .option else none
  | _ => none

def rival (s : Behavior) : Need → Behavior
  | .breath => {s with special := !s.special}
  | .cluster => {s with overlap := if s.overlap = .hiss then .bothHiss else .hiss}
  | .option => {s with overlap := if s.overlap = .hiss then .neither else .bothCluster}

theorem different_rival (s : Behavior) (r : Need) (h : Maximal s.overlap) :
    rival s r ≠ s := by
  obtain ⟨o,b⟩ := s
  rcases h with rfl | rfl <;> cases b <;> cases r <;> decide

theorem necessary_test (s : Behavior) (u : Need) (t : Test) (h : Maximal s.overlap)
    (a : accepts s t = true) (j : credit s t ≠ some u) :
    accepts (rival s u) t = true := by
  obtain ⟨o,b⟩ := s
  obtain ⟨v,d⟩ := t
  revert a j
  rcases h with rfl|rfl <;> cases b <;> cases u <;> cases v <;> cases d <;> decide


def outstanding (s t : Behavior) :=
  if s.special != t.special then Need.breath
  else if atCluster s.overlap != atCluster t.overlap then .cluster
  else .option

theorem decisive (s t : Behavior) (v : Test) (m : Maximal s.overlap)
    (a : accepts s v = true) (b : accepts t v = true)
    (h : credit s v = some (outstanding s t)) : t = s := by
  obtain ⟨o,c⟩ := s
  obtain ⟨p,d⟩ := t
  obtain ⟨u,f⟩ := v
  revert a b h
  rcases m with rfl|rfl <;> cases c <;> cases p <;> cases d <;>
    cases u <;> cases f <;> decide

def Enough (s : Behavior) (ts : List Test) :=
  ∀ u : Need, ∃ t ∈ ts, credit s t = some u

theorem determines {p : Rank} {xs : Data} (h : Fits p xs) :
    Forces p xs ↔ Maximal (behavior p).overlap ∧ Enough (behavior p) (log xs) := by
  have a := (explains_all h p).mp h
  constructor
  · intro k
    have m := ceiling k
    refine ⟨m,fun u => ?_⟩
    apply Classical.byContradiction
    intro miss
    let t := rival (behavior p) u
    have j : Can t (log xs) := fun v f =>
      necessary_test _ _ _ m (a v f) (fun g => miss ⟨v,f,g⟩)
    have y : Fits (representative t) xs := by rw [explains_all h,realized]; exact j
    have r := k.2 _ y
    rw [equivalence,realized] at r
    exact different_rival _ u m r.symm
  · rintro ⟨m,g⟩
    refine ⟨h,fun q j => ?_⟩
    obtain ⟨v,f,r⟩ := g (outstanding (behavior p) (behavior q))
    have b := (explains_all h q).mp j
    exact (equivalence ..).mpr (decisive _ _ v m (a v f) (b v f) r).symm

theorem minimum {p xs} (k : Forces p xs) : 3 ≤ xs.length := by
  have g := ((determines k.1).mp k).2
  have sub : tasks.map some ⊆ (log xs).map (credit (behavior p)) := by
    intro u h
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp h
    exact List.mem_map.mpr (g r)
  have b := Capacity.bound_by_cover (l := tasks.map some) (by decide) _ sub
  rw [List.length_map,log,List.length_map,List.length_map] at b
  exact b

end Panini.Whole.Khar
