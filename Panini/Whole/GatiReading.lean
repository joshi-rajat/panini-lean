import Panini.Whole.GatiErrors

/-!
# From admissible lengths back to complete label sets

The reference specification speaks about the names of actual words at
every position between the verbal particle and the root. This includes
gati without upasarga. Returning the name sets does not require a search
over their Cartesian product.
-/

namespace Panini.Whole.Gati
open Batch Certified.Particles
open Certified.Designations (ParticleName)
open B017 (Register)

def Verbal (r : Result) :=
  ParticleName.gati ∈ labels r ∨ ParticleName.upasarga ∈ labels r

theorem verbal_iff (r : Result) : Verbal r ↔ r.verbal = true := by
  cases r <;> simp [Verbal,labels,prior,Result.verbal]

def Assign : List Site → List Result → Prop
  | [], [] => True
  | x :: xs, r :: rs => Legal x r ∧ Assign xs rs
  | _, _ => False

def Positions (reg : Register) (b : Bool) (rs : List Result) :=
  ∀ m t r, rs = m ++ r :: t → Verbal r →
    reg = .vedic ∨ (b = true ∧ ∀ u ∈ m, Verbal u)

def Reading (reg : Register) (b : Bool) (xs : List Site) (rs : List Result) :=
  Assign xs rs ∧ Positions reg b rs

theorem positions (reg : Register) (b : Bool) (rs : List Result) :
    Positions reg b rs ↔ Stack.Spans reg b (rs.map Result.verbal) := by
  constructor
  · intro p m t e
    obtain ⟨l,k,rfl,rfl,h⟩ := List.map_eq_append_iff.mp e
    obtain ⟨r,u,rfl,ev,rfl⟩ := List.map_eq_cons_iff.mp h
    apply (Stack.permitted_iff ..).mpr
    rcases p l u r rfl ((verbal_iff ..).mpr ev) with v|⟨v,q⟩
    · exact .inl v
    refine .inr ⟨v,?_⟩
    intro x i
    obtain ⟨y,j,rfl⟩ := List.mem_map.mp i
    exact (verbal_iff _).mp (q y j)
  · rintro p m t r rfl v
    have h := p (m.map Result.verbal) (t.map Result.verbal)
      (by simp [(verbal_iff _).mp v])
    rcases (Stack.permitted_iff ..).mp h with z|⟨z,q⟩
    · exact .inl z
    · exact .inr ⟨z,fun u k => (verbal_iff _).mpr (q _ (List.mem_map.mpr ⟨u,k,rfl⟩))⟩

def restore (xs : List Site) (vs : List Bool) := List.zipWith decode xs vs

theorem forwards {xs : List Site} {vs : List Bool} (h : Fits xs vs) :
    Assign xs (restore xs vs) ∧ (restore xs vs).map Result.verbal = vs := by
  induction xs generalizing vs with
  | nil => cases vs <;> simp [Fits,Assign,restore] at h ⊢
  | cons x xs ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      obtain ⟨p,g⟩ := resolves x v h.1
      obtain ⟨t,k⟩ := ih h.2
      exact ⟨⟨p,t⟩,congr (congrArg List.cons g) k⟩

theorem backwards {xs : List Site} {rs : List Result} (h : Assign xs rs) :
    Fits xs (rs.map Result.verbal) ∧ restore xs (rs.map Result.verbal) = rs := by
  induction xs generalizing rs with
  | nil => cases rs <;> simp [Fits,Assign,restore] at h ⊢
  | cons x xs ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      obtain ⟨p,g⟩ := recovers x r h.1
      obtain ⟨t,k⟩ := ih h.2
      exact ⟨⟨p,t⟩,congr (congrArg List.cons g) k⟩

def enumerate (b : Bool) (xs : List Site) :=
  (sizes b xs).map fun k => restore xs (bits xs.length k)

-- connects: Panini.Whole.GatiBounds | Panini.Whole.GatiNames | enumerate_iff | Exactly one vector of full label sets per admissible length for an ordinary span.
theorem enumerate_iff (b : Bool) (xs : List Site) (rs : List Result) :
    rs ∈ enumerate b xs ↔ Reading .ordinary b xs rs := by
  rw [enumerate,List.mem_map,Reading,positions]
  constructor
  · rintro ⟨k,h,rfl⟩
    obtain ⟨p,m⟩ := (every_length b xs _).mpr ⟨k,h,rfl⟩
    obtain ⟨q,e⟩ := forwards p
    exact ⟨q,e.symm ▸ m⟩
  · rintro ⟨p,q⟩
    obtain ⟨f,e⟩ := backwards p
    obtain ⟨k,h,r⟩ := (every_length b xs _).mp ⟨f,q⟩
    exact ⟨k,h,r ▸ e⟩


theorem distinct (b : Bool) (xs : List Site) : (enumerate b xs).Nodup := by
  have recover (k : Nat) (p : k ∈ sizes b xs) :
      ((restore xs (bits xs.length k)).map Result.verbal).count true = k := by
    have h := (every_length ..).mpr ⟨k,p,rfl⟩
    rw [(forwards h.1).2]
    exact (at_most _ _ (Nat.le_trans ((in_range_iff ..).mp p).2.1 (bounds xs).2)).2
  have nd : (sizes b xs).Nodup := List.nodup_range'
  apply List.pairwise_map.mpr
  exact nd.imp_of_mem fun {k j} u v n e => n <| (recover k u).symm.trans
    ((congrArg (fun z : List Result => (z.map Result.verbal).count true) e).trans (recover j v))

theorem size (b : Bool) (xs : List Site) :
    (enumerate b xs).length = (if b then upper xs else 0) + 1 - lower xs := by
  simp [enumerate,sizes]

theorem reason (b : Bool) (xs : List Site) :
    (enumerate b xs = []) ↔ ∃ e, Reason b xs e := by
  rw [← obstruction]
  constructor
  · rintro h ⟨vs,p⟩
    obtain ⟨k,m,rfl⟩ := (every_length ..).mp p
    have g : restore xs (bits xs.length k) ∈ enumerate b xs := List.mem_map.mpr ⟨_,m,rfl⟩
    rw [h] at g
    contradiction
  · intro h
    apply Classical.byContradiction
    intro z
    obtain ⟨rs,j⟩ := List.exists_mem_of_ne_nil _ z
    obtain ⟨k,p,rfl⟩ := List.mem_map.mp j
    exact h ⟨_,(every_length ..).mpr ⟨_,p,rfl⟩⟩

end Panini.Whole.Gati
