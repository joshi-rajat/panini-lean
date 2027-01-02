import Panini.Whole.DeclChanges

/-!
# All simultaneous assignments of object and location roles

For a fixed actor, represent the winning objects by the subsequence
of participants that receive that label. Guessing more objects can
add support for locations, and so can only reduce this subsequence
in the next round. Iterate lower and upper bounds, enumerate the
remaining choices, and check each choice against the full equations.

The iteration budget affects cost only. Neither convergence nor
acyclicity of the locations is assumed.
-/

namespace Panini.Whole.DeclEquilibria
open Certified.CaseAssignment (Role)
open DeclOrders (Rank winner)
open DeclGround (Facts)
open DeclFeedback (State advance Fixed)
open DeclCycle (finalRole)

variable (x : Rank) (f : Facts) (a : Nat)

private theorem loses : ∀ y ∈ DeclOrders.ranks, ∀ p ∈ DeclPriority.profiles,
    winner y {p with locus := true} = some Role.object →
    winner y {p with locus := false} = some Role.object := by
  decide +kernel

theorem reverse {u v : State} (h : DeclChanges.Below u v) :
    DeclChanges.Below (advance x f a v) (advance x f a u) := by
  intro i
  have k := DeclChanges.mono h f a i
  have e := loses x (DeclOrders.all_ranks x) _
    ((DeclPriority.mem _).mpr (DeclProfile.proper f a i))
  simp only [advance,DeclFeedback.proposals,beq_iff_eq]
  cases l : DeclFeedback.site f a u i <;> cases r : DeclFeedback.site f a v i
  · exact id
  · exact e
  · exact False.elim (by rw [k l] at r; contradiction)
  · exact id

def mask (s : State) := f.participants.filter s

def step (xs : List Nat) := mask f (advance x f a xs.contains)

theorem anti {xs ys : List Nat} (h : xs ⊆ ys) : step x f a ys ⊆ step x f a xs := by
  intro i m
  obtain ⟨b,k⟩ := List.mem_filter.mp m
  have sub : DeclChanges.Below xs.contains ys.contains :=
    fun _ u => List.contains_iff_mem.mpr (h (List.contains_iff_mem.mp u))
  exact List.mem_filter.mpr ⟨b,reverse x f a sub i k⟩

theorem restore (s : State) : mask f (mask f s).contains = mask f s := by
  apply List.filter_congr
  intro i m
  simp [mask,List.contains_iff_mem,m]

theorem roles (s : State) :
    finalRole x f a (mask f s).contains = finalRole x f a s := by
  funext i
  have t : f.participants.filter (mask f s).contains = f.participants.filter s :=
    restore f s
  simp only [finalRole,DeclFeedback.proposals,DeclFeedback.site,t]

theorem advance_mask (s : State) :
    advance x f a (mask f s).contains = advance x f a s := by
  exact congrArg (fun g : Nat → Option Role => fun i => g i == some .object)
    (roles x f a s)

theorem closed (xs : List Nat) :
    step x f a xs = xs ↔ ∃ s, Fixed x f a s ∧ xs = mask f s := by
  constructor
  · intro e
    refine ⟨advance x f a xs.contains,?_,e.symm⟩
    have k := advance_mask x f a (advance x f a xs.contains)
    change advance x f a (step x f a xs).contains = _ at k
    rw [e] at k
    exact k.symm
  · rintro ⟨s,h,rfl⟩
    rw [step,advance_mask,show advance x f a s = s from h]

def bounds : Nat → List Nat × List Nat
  | 0 => ([],f.participants)
  | n+1 =>
    let prev := bounds n
    (step x f a prev.2,step x f a prev.1)

theorem inside (xs : List Nat) (h : step x f a xs = xs) (n : Nat) :
    (bounds x f a n).1 ⊆ xs ∧ xs ⊆ (bounds x f a n).2 := by
  induction n with
  | zero =>
    refine ⟨List.nil_subset _,?_⟩
    conv => lhs; rw [← h]
    exact fun _ m => (List.mem_filter.mp m).1
  | succ n ih =>
    have lo := anti x f a ih.2
    have hi := anti x f a ih.1
    rw [h] at lo hi
    exact ⟨lo,hi⟩

def choices (lo hi : List Nat) : List Nat → List (List Nat)
  | [] => [[]]
  | i :: is =>
    let rest := choices lo hi is
    if i ∈ lo then rest.map (i :: ·)
    else if i ∈ hi then rest ++ rest.map (i :: ·)
    else rest

theorem includes (lo hi is : List Nat) (s : State) (l : ∀ i ∈ lo, s i = true)
    (u : ∀ i ∈ is, s i = true → i ∈ hi) :
    is.filter s ∈ choices lo hi is := by
  induction is with
  | nil => simp [choices]
  | cons i is ih =>
    have e := ih (fun j m => u j (List.mem_cons_of_mem _ m))
    have c := List.mem_map_of_mem (f := (i :: ·)) e
    by_cases k : i ∈ lo
    · rw [choices,if_pos k,List.filter_cons_of_pos (l i k)]
      exact c
    rw [choices,if_neg k]
    cases m : s i with
    | true =>
      rw [if_pos (u i List.mem_cons_self m),List.filter_cons_of_pos m]
      exact List.mem_append_right _ c
    | false =>
      simp only [List.filter_cons,m,Bool.false_eq_true,if_false]
      split
      · exact List.mem_append_left _ e
      · exact e

def solve (n : Nat) :=
  let b := bounds x f a n
  Unknown.unique ((choices b.1 b.2 f.participants).filter fun xs => step x f a xs == xs)

theorem unique (n : Nat) : (solve x f a n).Nodup := Unknown.nodup _

theorem solutions (n : Nat) (xs : List Nat) :
    xs ∈ solve x f a n ↔ ∃ s, Fixed x f a s ∧ xs = mask f s := by
  simp only [solve,Unknown.mem_unique,List.mem_filter,beq_iff_eq]
  constructor
  · exact fun h => (closed ..).mp h.2
  · rintro ⟨s,h,rfl⟩
    have e := (closed ..).mpr ⟨s,h,rfl⟩
    obtain ⟨l,u⟩ := inside x f a _ e n
    exact ⟨includes _ _ _ s (fun _ m => (List.mem_filter.mp (l m)).2)
      (fun _ m k => u (List.mem_filter.mpr ⟨m,k⟩)),e⟩

theorem distinguish {s t : State} (h : Fixed x f a s) (k : Fixed x f a t) :
    mask f s = mask f t ↔ s = t := by
  constructor
  · intro e
    calc
      s = advance x f a (mask f s).contains := ((advance_mask ..).trans h).symm
      _ = advance x f a (mask f t).contains := by rw [e]
      _ = t := (advance_mask ..).trans k
  · exact congrArg (mask f)

end Panini.Whole.DeclEquilibria
