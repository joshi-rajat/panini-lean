import Panini.Whole.DeclTwinChain

/-!
# What can pitch determine about the last actor?

Count complete grammatical readings that pass an arbitrary test on
the last actor. With no initial identity, each additional inconclusive
pair doubles the number of readings of each final identity.
-/

namespace Panini.Whole.DeclTwinCount

open DeclAdjacent (paths build read)
open DeclChain (Report)
open DeclStory (Reading)
open DeclTwinChain
open DeclPitchActor (scene)
open DeclInfer (trial)

def ends (accept : Nat → Bool) : Nat → List Reading → Bool
  | i,[] => accept i
  | _,z :: zs => ends accept z.1 zs

def keep (accept : Nat → Bool) (r : Report) := ends accept r.1.2.2.1 r.2

def count (accept : Nat → Bool) (u : Nat) (cs : List Clue) (first i : Bool) :=
  ((paths (trial u) true (atScene first) (reading first i) (chain cs)).filter
    (ends accept (who i))).length

def total (accept : Nat → Bool) (u : Nat) (cs : List Clue) :=
  ((read (trial u) true scene (chain cs)).filter (keep accept)).length

variable (p : Nat → Bool) (u : Nat) (cs : List Clue) (first i : Bool)

theorem start :
    total p u cs = ((starts u).map fun z =>
      ((paths (trial u) true scene z (chain cs)).filter (ends p z.1)).length).sum := by
  simp only [total,DeclAdjacent.read,List.filter_flatMap,List.filter_map,List.length_flatMap,
    List.length_map,keep,starts,List.map_map,Function.comp_def]

theorem step (c : Clue) :
    count p u (c :: cs) first i =
      ((allowed i c).map (count p u cs false)).sum := by
  simp only [count,chain,List.map_cons,paths,transition,List.filter_flatMap,List.filter_map,
    List.length_flatMap,List.length_map,List.map_map,Function.comp_def,ends]
  cases c <;> cases i <;> rfl

theorem done :
    count p u [] first i = (p (who i)).toNat := by
  cases h : p (who i) <;> simp [count,chain,paths,ends,h]

theorem balance :
    count p u cs first false + count p u cs first true =
      2 ^ (cs.count .either) * ((p 7).toNat + (p 8).toNat) := by
  induction cs generalizing first with
  | nil => simp [done,who]
  | cons c cs ih =>
    rw [step,step]
    cases c <;> simp [allowed,List.count_cons,Nat.pow_succ,Nat.mul_two,Nat.add_mul] <;>
      have h := ih false <;> omega

theorem free :
    total p 4 cs = 2 ^ (cs.count .either) * ((p 7).toNat + (p 8).toNat) := by
  rw [start,initial.1]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
  exact balance p 4 cs true

theorem finalIdentity (j : Bool) :
    total (· == who j) 4 cs = 2 ^ (cs.count .either) := by
  rw [free]
  cases j <;> simp [who]

theorem allReports :
    (build (trial 4) true scene (chain cs)).1 = 2 ^ (cs.count .either + 1) := by
  have h := free (fun _ => true) cs
  rw [(DeclAdjacent.correct ..).1,Nat.pow_succ]
  have f (k : Nat) (zs : List Reading) : ends (fun _ => true) k zs = true := by
    induction zs generalizing k <;> simp_all only [ends]
  unfold total at h
  rw [List.filter_eq_self.mpr (fun z _ => f z.1.2.2.1 z.2)] at h
  exact h


/-- A previously named traveller prevents that person from taking
the initial actor role in this example. -/
theorem fixed :
    total p (who (!i)) cs = count p (who (!i)) cs true i := by
  rw [start]
  cases i
  · rw [show who (!false) = 8 from rfl,initial.2.2]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    rfl
  · rw [show who (!true) = 7 from rfl,initial.2.1]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    rfl

def last (cs : List Clue) (i : Bool) :=
  if cs.count .different % 2 = 0 then i else !i

theorem switch : last (.different :: cs) i = last cs (!i) := by
  simp only [last,List.count_cons_self]
  split <;> split <;> first | rfl | exact (Bool.not_not _).symm | omega

theorem constrained :
    count p u cs first i =
      if cs.count .either = 0 then (p (who (last cs i))).toNat
      else 2 ^ (cs.count .either - 1) * ((p 7).toNat + (p 8).toNat) := by
  induction cs generalizing first i with
  | nil => simp [done,last]
  | cons c cs ih =>
    rw [step]
    cases c with
    | same =>
      simpa [allowed,List.count_cons,last] using ih false i
    | different =>
      rw [switch]
      simp [allowed,List.count_cons,ih]
    | either =>
      simp [allowed,List.count_cons,balance]

/-- If every pair distinguishes identity from difference, a known
first actor pins down the final one by parity. Any inconclusive pair
releases the final identity, with equally many reports on each side. -/
theorem endpoints (j : Bool) :
    total (· == who j) (who (!i)) cs =
      if cs.count .either = 0 then (last cs i == j).toNat
      else 2 ^ (cs.count .either - 1) := by
  rw [fixed,constrained]
  have eq (a b : Bool) : (who a == who b) = (a == b) := by cases a <;> cases b <;> rfl
  rw [eq]
  cases j <;> simp [show who true = 8 from rfl,show who false = 7 from rfl]

end Panini.Whole.DeclTwinCount
