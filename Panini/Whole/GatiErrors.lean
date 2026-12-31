import Panini.Whole.GatiBounds

/-!
# Explaining a failed placement

A rejected side has a required verbal marking after the root, or an
interruption strictly between a required verbal particle and the root.
The reported positions count outwards from zero on the chosen side.
-/

namespace Panini.Whole.Gati
open Batch Certified.Particles

def Forced (xs : List Site) (i : Nat) (v : Bool) :=
  ∃ x, xs[i]? = some x ∧ ¬ Eligible x (!v)

theorem inside {xs : List Site} {i : Nat} {v : Bool} (p : Forced xs i v) : i < xs.length := by
  obtain ⟨x,h,_⟩ := p
  exact ((List.getElem?_eq_some_iff).mp h).choose

theorem first (x : Site) (xs : List Site) (v : Bool) :
    Forced (x :: xs) 0 v ↔ ¬Eligible x (!v) := by simp [Forced]

theorem next (x : Site) (xs : List Site) (i : Nat) (v : Bool) :
    Forced (x :: xs) (i+1) v ↔ Forced xs i v := by simp [Forced]

theorem farthest (xs : List Site) (i : Nat) (p : Forced xs i true) : i < lower xs := by
  induction xs generalizing i with
  | nil => have h := inside p; simp at h
  | cons x xs ih =>
    rw [lower]
    cases i with
    | zero =>
      have k : checked x xs.length false ≠ true :=
        fun e => ((first ..).mp p) ((checked_iff ..).mp e)
      simp [k]
    | succ i =>
      have h := ih i ((next ..).mp p)
      simp [show lower xs ≠ 0 by omega,h]

theorem nearest (xs : List Site) (i : Nat) (p : Forced xs i false) : upper xs ≤ i := by
  induction xs generalizing i with
  | nil => have h := inside p; simp at h
  | cons x xs ih =>
    rw [upper]
    cases i with
    | zero =>
      have k : checked x xs.length true ≠ true :=
        fun e => ((first ..).mp p) ((checked_iff ..).mp e)
      simp [k]
    | succ i =>
      have h := ih i ((next ..).mp p)
      split <;> omega

theorem high_witness (xs : List Site) (h : 0 < lower xs) :
    Forced xs (lower xs - 1) true := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [lower] at h ⊢
    by_cases k : lower xs = 0
    · by_cases p : checked x xs.length false = true
      · simp [k,p] at h
      · simp [k,p,first,← checked_iff x xs.length]
    · have u := ih (by omega)
      obtain ⟨m,e⟩ := Nat.exists_eq_succ_of_ne_zero k
      simp [e,next] at u ⊢
      exact u

theorem low_witness (xs : List Site) (h : upper xs < xs.length) :
    Forced xs (upper xs) false := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases k : checked x xs.length true = true
    · simp [upper,k] at h
      simpa [upper,k,next] using ih h
    · simp [upper,k,first,← checked_iff x xs.length]


inductive Error where
  | interruption (near far : Nat)
  | following (far : Nat)
  deriving Repr, DecidableEq

def Reason (b : Bool) (xs : List Site) : Error → Prop
  | .interruption i j => b = true ∧ i < j ∧ Forced xs i false ∧ Forced xs j true
  | .following j => b = false ∧ Forced xs j true

def explain (b : Bool) (xs : List Site) :=
  let l := lower xs
  let u := upper xs
  if b then
    if u < l then some (Error.interruption u (l-1)) else none
  else
    if 0 < l then some (Error.following (l-1)) else none

theorem certificate (b : Bool) (xs : List Site) (e : Error) (h : explain b xs = some e) :
    Reason b xs e := by
  cases b
  · simp only [explain,Bool.false_eq_true,if_false] at h
    split at h
    · obtain rfl := Option.some.inj h
      exact ⟨rfl,high_witness _ (by assumption)⟩
    · contradiction
  · simp only [explain,if_true] at h
    split at h
    · rename_i g
      obtain rfl := Option.some.inj h
      have l := low_witness xs (Nat.lt_of_lt_of_le g (bounds xs).1)
      have m := high_witness xs (by omega)
      refine ⟨rfl,?_,l,m⟩
      have f : upper xs ≠ lower xs - 1 := by
        intro v
        rw [v] at l
        obtain ⟨x,a,k⟩ := l
        obtain ⟨y,c,z⟩ := m
        obtain rfl := Option.some.inj (a.symm.trans c)
        exact (possible _).elim z k
      omega
    · contradiction

theorem blocks (b : Bool) (xs : List Site) (e : Error) (p : Reason b xs e)
    (vs : List Bool) (a : LegalBits b xs vs) : False := by
  obtain ⟨k,u,_⟩ := (every_length ..).mp a
  obtain ⟨m,n,w⟩ := (in_range_iff ..).mp u
  cases e with
  | interruption i j =>
    obtain ⟨_,t,g,f⟩ := p
    have x := nearest _ _ g
    have y := farthest _ _ f
    omega
  | following j =>
    have x := farthest _ _ p.2
    have y := w p.1
    omega

-- connects: Panini.Whole.GatiBounds | Panini.Whole.GatiDecisions | obstruction | Every failed ordinary placement has a witness of one of two kinds. Each witness rules out all placements.
theorem obstruction (b : Bool) (xs : List Site) :
    (¬∃ vs, LegalBits b xs vs) ↔ ∃ e, Reason b xs e := by
  constructor
  · intro h
    have k : explain b xs ≠ none := by
      intro r
      apply h
      refine ⟨_,(every_length ..).mpr ⟨lower xs,(in_range_iff ..).mpr ?_,rfl⟩⟩
      cases b <;> simp [explain] at r ⊢
      · simp [r]
      · exact r
    cases v : explain b xs with
    | none => contradiction
    | some e => exact ⟨e,certificate _ _ _ v⟩
  · rintro ⟨e,p⟩ ⟨vs,a⟩
    exact blocks b xs e p vs a

end Panini.Whole.Gati
