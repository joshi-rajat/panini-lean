import Panini.Whole.KharBehavior

/-!
# Extracting two sets of evidence from a list of finished words
-/

namespace Panini.Whole.Khar.Edge

def Fits (p : Policy) (xs : Ru.Data) :=
  ∀ i w, (i,w) ∈ xs → w ∈ (grammar p).outputs i

def Forces (p : Policy) (xs : Ru.Data) :=
  Fits p xs ∧ ∀ q, Fits q xs → Equivalent p q

def read (i : Ru.Site) (w : String) :=
  (w.data.drop (i.body ++ "a").data.length).headD '?'

theorem reads (i : Ru.Site) (z : Char) : read i (render i z) = z := by
  unfold read render
  rw [String.append_assoc (i.body ++ "a"),String.data_append (i.body ++ "a"),List.drop_left]
  rfl

def first (xs : Ru.Data) := xs.filter fun a => (next a.1).isNone

def observe (i : Ru.Site) (w : String) :=
  (next i).map fun j => (j,read i w)

def last (xs : Ru.Data) := xs.filterMap fun a => observe a.1 a.2

theorem size (xs : Ru.Data) : (first xs).length + (last xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    unfold first last observe at *
    cases h : next a.1 <;> simp [h] <;> omega

theorem decompose {p xs} (a : Fits p xs) (q : Policy) :
    Fits q xs ↔ Ru.Fits q.early (first xs) ∧ Khar.Fits q.late (last xs) := by
  constructor
  · intro f
    constructor
    · intro i w k
      obtain ⟨v,h⟩ := List.mem_filter.mp k
      have j : next i = none := Option.isNone_iff_eq_none.mp h
      rw [← ordinary q j]
      exact f _ _ v
    · intro u z k
      obtain ⟨⟨i,w⟩,v,h⟩ := List.mem_filterMap.mp k
      obtain ⟨r,t,j⟩ := Option.map_eq_some'.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj j
      have b := f _ _ v
      change next i = some r at t
      rw [hard q t] at b
      obtain ⟨y,g,rfl⟩ := List.mem_map.mp b
      rw [reads]
      exact g
  · rintro ⟨l,f⟩ i w k
    cases h : next i with
    | none =>
      rw [ordinary q h]
      exact l _ _ (List.mem_filter.mpr ⟨k,Option.isNone_iff_eq_none.mpr h⟩)
    | some u =>
      have v := a i w k
      rw [hard p h] at v
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp v
      rw [recover q h]
      apply f
      exact List.mem_filterMap.mpr ⟨(i,_),k,by simp [observe,h,reads]⟩


theorem product {p xs} (a : Fits p xs) :
    Forces p xs ↔ Ru.Determines (first xs) p.early ∧ Khar.Forces p.late (last xs) := by
  obtain ⟨u,v⟩ := (decompose a p).mp a
  constructor
  · rintro ⟨_,f⟩
    constructor
    · intro q k
      have e := (equivalence ..).mp (f ⟨q,p.late⟩ ((decompose a _).mpr ⟨k,v⟩))
      exact (Ru.equivalence ..).mpr (Prod.mk.inj e).1
    · refine ⟨v,fun q k => ?_⟩
      have e := (equivalence ..).mp (f ⟨p.early,q⟩ ((decompose a _).mpr ⟨u,k⟩))
      exact (Khar.equivalence ..).mpr (Prod.mk.inj e).2
  · rintro ⟨j,f⟩
    refine ⟨a,fun q h => ?_⟩
    obtain ⟨m,n⟩ := (decompose a q).mp h
    exact (equivalence ..).mpr (Prod.ext ((Ru.equivalence ..).mp (j _ m))
      ((Khar.equivalence ..).mp (f.2 _ n)))

theorem lower {p xs} (h : Forces p xs) : 5 ≤ xs.length := by
  obtain ⟨j,f⟩ := (product h.1).mp h
  have v := Ru.lower_bound ((decompose h.1 p).mp h.1).1 j
  have n := Khar.minimum f
  rw [← size]
  omega

end Panini.Whole.Khar.Edge
