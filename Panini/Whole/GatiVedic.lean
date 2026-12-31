import Panini.Whole.GatiReading
import Panini.Whole.StackIndex

/-!
# Vedic solutions and direct lookup of any labeling

The local ambiguity is binary even in the enlarged space of possible
labels. The register removes only the positional restrictions. It
cannot restore an inadmissible label.
-/

namespace Panini.Whole.Gati
open Batch Certified.Particles

def allBits : List Site → List (List Bool)
  | [] => [[]]
  | x :: xs =>
    let ts := allBits xs
    Stack.extend true (checked x xs.length true) ts ++
      Stack.extend false (checked x xs.length false) ts

theorem all_iff (xs : List Site) (vs : List Bool) :
    vs ∈ allBits xs ↔ Fits xs vs := by
  induction xs generalizing vs with
  | nil => cases vs <;> simp [allBits,Fits]
  | cons x xs ih =>
    cases vs with
    | nil => simp [allBits,Stack.extended,Fits]
    | cons v vs =>
      cases v <;> simp [allBits,Stack.extended,Fits,checked_iff,ih]

theorem nodup (xs : List Site) : (allBits xs).Nodup := by
  induction xs with
  | nil => simp [allBits]
  | cons x xs ih => exact Stack.disjoint _ _ ih ih

def vedic (xs : List Site) := (allBits xs).map (restore xs)

theorem vedic_iff (b : Bool) (xs : List Site) (rs : List Result) :
    rs ∈ vedic xs ↔ Reading .vedic b xs rs := by
  simp only [vedic,List.mem_map,all_iff,Reading,positions,Stack.vedic,and_true]
  constructor
  · rintro ⟨_,p,rfl⟩
    exact (forwards p).1
  · intro h
    exact ⟨_,backwards h⟩

theorem unique (xs : List Site) : (vedic xs).Nodup := by
  apply List.pairwise_map.mpr
  exact (nodup xs).imp_of_mem fun {u v} p q n f => n <|
    (forwards ((all_iff ..).mp p)).2.symm.trans
      ((congrArg (List.map Result.verbal) f).trans (forwards ((all_iff ..).mp q)).2)

def branching (x : Site) := permit x true && permit x false

theorem branching_iff (x : Site) : branching x = true ↔ Ambiguous x := by
  rw [branching,Bool.and_eq_true,permit_iff,permit_iff,ambiguity]

def index : List Site → Stack.Index
  | [] => Stack.singleton
  | x :: xs =>
    let t := index xs
    Stack.join (Stack.push true (checked x xs.length true) t)
      (Stack.push false (checked x xs.length false) t)

theorem correct (xs : List Site) : (index xs).Realizes (allBits xs) := by
  induction xs with
  | nil => exact Stack.at_end
  | cons x xs ih => exact Stack.concatenated (Stack.prepended _ _ ih) (Stack.prepended _ _ ih)

def lookup (xs : List Site) (i : Nat) := ((index xs).get i).map (restore xs)

theorem direct (xs : List Site) (i : Nat) : lookup xs i = (vedic xs)[i]? := by
  rw [lookup,vedic,List.getElem?_map,(correct xs).2]

theorem population (xs : List Site) :
    (vedic xs).length = 2 ^ (xs.filter branching).length := by
  simp only [vedic,List.length_map]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have j : permit x false = true ∨ permit x true = true := by
      rw [permit_iff,permit_iff]
      exact possible _
    have m (v : Bool) : checked x xs.length v = permit x v :=
      Bool.eq_iff_iff.mpr ((checked_iff ..).trans (permit_iff ..).symm)
    cases p : permit x true <;> cases q : permit x false <;>
      simp [p,q,allBits,Stack.extend_length,ih,List.filter_cons,branching,m,
        Nat.pow_succ,Nat.mul_two] at j ⊢

end Panini.Whole.Gati
