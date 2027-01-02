import Panini.Whole.DeclPriority
import Panini.Whole.Unknown

/-!
# Observing the priority of competing role grants

A counterfactual experiment on the local profile of DeclPriority.
Keep the actor exclusive. Try every strict ranking of the four
remaining proposals at one designation slot. The response reports
a role, so both object provisions return the same label. As in
DeclGround, a positive foremost goal (1.4.49) and the zero-priority
incidental alternative (1.4.50) cannot hold of the same participant
in the same reading. Either can compete with the means (1.4.42)
or support (1.4.45), or with both.

The catalog order agrees with DeclPriority.resolve. The other
orders are comparison functions, with no attribution to a school
and no claim that the grammar licenses arbitrary reorderings.
-/

namespace Panini.Whole.DeclOrders
open Certified.CaseAssignment (Role)
open DeclPriority (Profile Proper profiles)

inductive Grant where
  | instrument | locus | desired | incidental
  deriving DecidableEq, Repr

def grants : List Grant := [.incidental,.desired,.locus,.instrument]

/-- Highest priority first. Every grant occurs exactly once. -/
abbrev Rank := {xs : List Grant // xs.Perm grants}

def catalog : Rank := ⟨grants,.refl _⟩

def active (p : Profile) : Grant → Bool
  | .instrument => p.instrument
  | .locus => p.locus
  | .desired => p.desired
  | .incidental => p.incidental

def role : Grant → Role
  | .instrument => .instrument
  | .locus => .locus
  | .desired | .incidental => .object

def winner (rank : Rank) (p : Profile) : Option Role :=
  if p.agent then some .agent else (rank.val.find? (active p)).map role

theorem catalog_eq (p : Profile) : winner catalog p = DeclPriority.resolve p := by
  rcases p with ⟨a,i,l,d,u⟩
  cases a <;> cases i <;> cases l <;> cases d <;> cases u <;> rfl

private def orders : Nat → List Grant → List (List Grant)
  | 0,xs => [xs]
  | n+1,xs => xs.flatMap fun x => (orders n (xs.erase x)).map (x :: ·)

private theorem orders_iff (xs ys : List Grant) :
    ys ∈ orders xs.length xs ↔ ys.Perm xs := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => simp [orders]
    | cons => simp [orders,List.mem_flatMap]
  | cons y ys ih =>
    cases xs with
    | nil => simp [orders]
    | cons x xs =>
      rw [List.length_cons,orders,List.mem_flatMap,List.cons_perm_iff_perm_erase]
      have l (h : y ∈ x :: xs) : ((x :: xs).erase y).length = xs.length :=
        List.length_erase_of_mem h
      constructor
      · rintro ⟨b,h,j⟩
        obtain ⟨zs,k,e⟩ := List.mem_map.mp j
        cases e
        exact ⟨h,(ih _).mp (by rw [l h]; exact k)⟩
      · rintro ⟨h,j⟩
        have k := (ih _).mpr j
        rw [l h] at k
        exact ⟨y,h,List.mem_map.mpr ⟨ys,k,rfl⟩⟩

def ranks : List Rank :=
  (orders grants.length grants).attach.map fun xs => ⟨xs.val,(orders_iff ..).mp xs.property⟩

theorem all_ranks (x : Rank) : x ∈ ranks := by
  let xs := (⟨x.val,(orders_iff ..).mpr x.property⟩ : {l // l ∈ orders grants.length grants})
  exact List.mem_map.mpr ⟨xs,List.mem_attach _ _,rfl⟩

theorem twenty_four : ranks.Nodup ∧ ranks.length = 24 := by decide +kernel

/-- The comparisons I with L, I with D, I with U, L with D, L with U
in that order. D means desired and U means unintended. -/
def five : List Profile :=
  [⟨false,true,true,false,false⟩,
   ⟨false,true,false,true,false⟩,
   ⟨false,true,false,false,true⟩,
   ⟨false,false,true,true,false⟩,
   ⟨false,false,true,false,true⟩]

theorem proper {p : Profile} (h : p ∈ five) : Proper p :=
  (by decide : ∀ z ∈ five, Proper z) p h

abbrev Answers := List (Option Role)

def signature (x : Rank) : Answers := five.map (winner x)

/-- First compare means and support if necessary. Then compare the
survivor with the one available object provision. -/
def predict (ans : Answers) (p : Profile) : Option Role :=
  match ans with
  | [il,id,iu,ld,lu] =>
    if p.agent then some .agent else
    let earlier :=
      if p.instrument then (if p.locus then il else some .instrument)
      else if p.locus then some .locus else none
    match earlier with
    | some .instrument => if p.desired then id else if p.incidental then iu else earlier
    | some .locus => if p.desired then ld else if p.incidental then lu else earlier
    | _ => if p.desired || p.incidental then some .object else none
  | _ => none

private theorem comparison :
    ∀ x ∈ ranks, ∀ p ∈ profiles, predict (signature x) p = winner x p := by decide +kernel

theorem recover (x : Rank) (p : Profile) (h : Proper p) :
    predict (signature x) p = winner x p :=
  comparison x (all_ranks x) p ((DeclPriority.mem p).mpr h)

theorem complete (x y : Rank) :
    (∀ p ∈ five, winner x p = winner y p) ↔ ∀ p, Proper p → winner x p = winner y p := by
  constructor
  · intro a p h
    have e : signature x = signature y := List.map_inj_left.mpr a
    rw [← recover x p h,← recover y p h,e]
  · exact fun a p h => a p (proper h)

def signatures := Unknown.unique (ranks.map signature)

theorem eighteen : signatures.Nodup ∧ signatures.length = 18 := by
  exact ⟨Unknown.nodup _,by decide +kernel⟩

theorem signatures_iff (s : Answers) : s ∈ signatures ↔ ∃ x, signature x = s := by
  simp only [signatures,Unknown.mem_unique,List.mem_map,all_ranks,true_and]

theorem same (x y : Rank) :
    signature x = signature y ↔ ∀ p, Proper p → winner x p = winner y p :=
  List.map_inj_left.trans (complete x y)

/-- Extensional functions on the proper domain. -/
abbrev Choice := {p : Profile // Proper p} → Option Role

def behavior (x : Rank) : Choice := fun p => winner x p.val
def replay (s : Answers) : Choice := fun p => predict s p.val
def functions : List Choice := signatures.map replay

theorem replay_eq (x : Rank) : replay (signature x) = behavior x := by
  funext p
  exact recover x p.val p.property

theorem membership (f : Choice) : f ∈ functions ↔ ∃ x, behavior x = f := by
  simp only [functions,List.mem_map,signatures_iff]
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨x,(replay_eq x).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,⟨x,rfl⟩,replay_eq x⟩

theorem distinct_functions : functions.Nodup ∧ functions.length = 18 := by
  refine ⟨List.pairwise_map.mpr (List.Pairwise.imp_of_mem ?_ eighteen.1), ?_⟩
  · intro s t hs ht ne e
    obtain ⟨x,rfl⟩ := (signatures_iff s).mp hs
    obtain ⟨y,rfl⟩ := (signatures_iff t).mp ht
    change replay (signature x) = replay (signature y) at e
    rw [replay_eq, replay_eq] at e
    exact ne ((same x y).mpr fun p hp => congrFun e ⟨p,hp⟩)
  · rw [functions,List.length_map,eighteen.2]

/-! ## What remains invisible

When the two object provisions are adjacent they have identical
comparisons with every competitor they can actually meet. If
separated, a test against an intervening competitor separates them.
-/

def neighbors : List Grant → Bool
  | .desired :: .incidental :: _ | .incidental :: .desired :: _ => true
  | _ :: rest => neighbors rest
  | [] => false

def exchange : Grant → Grant
  | .desired => .incidental
  | .incidental => .desired
  | g => g

private theorem hidden : ∀ x ∈ ranks, ∀ y ∈ ranks,
    (signature x = signature y ↔ x.val = y.val ∨
      (neighbors x.val = true ∧ x.val.map exchange = y.val)) := by
  decide +kernel

theorem classification (x y : Rank) :
    (∀ p, Proper p → winner x p = winner y p) ↔
      x = y ∨ (neighbors x.val = true ∧ x.val.map exchange = y.val) := by
  rw [← same,hidden x (all_ranks x) y (all_ranks y),Subtype.ext_iff]

theorem catalog_ambiguity : ∃ y : Rank, y ≠ catalog ∧
    ∀ p, Proper p → winner y p = DeclPriority.resolve p := by
  let y : Rank := ⟨[.desired,.incidental,.locus,.instrument],by decide⟩
  refine ⟨y,by decide,fun p h => ?_⟩
  rw [← catalog_eq]
  exact (classification y catalog).mpr (.inr ⟨rfl,rfl⟩) p h

/-! ## Every pair is indispensable

Put the two competitors below both other grants, then swap just
those bottom two. Any extra proposal hides the comparison.
-/

private def bottom (x y a b : Grant) (h : [x,y,a,b].Perm grants) : Rank × Rank :=
  (⟨_,h⟩,⟨[x,y,b,a],(List.Perm.cons x (List.Perm.cons y (List.Perm.swap ..))).trans h⟩)

private def opponents (p : Profile) : Rank × Rank :=
  if p.instrument then
    if p.locus then bottom .desired .incidental .instrument .locus (by decide)
    else if p.desired then bottom .locus .incidental .instrument .desired (by decide)
    else bottom .locus .desired .instrument .incidental (by decide)
  else if p.desired then bottom .instrument .incidental .locus .desired (by decide)
  else bottom .instrument .desired .locus .incidental (by decide)

private theorem witnesses : ∀ z ∈ five, ∀ p ∈ profiles,
    (winner (opponents z).1 p = winner (opponents z).2 p ↔ p ≠ z) := by
  decide +kernel

theorem isolated {z : Profile} (h : z ∈ five) :
    ∃ x y : Rank, ∀ p, Proper p → (winner x p = winner y p ↔ p ≠ z) :=
  ⟨(opponents z).1,(opponents z).2,fun p ok =>
    witnesses z h p ((DeclPriority.mem p).mpr ok)⟩

def Identifies (tests : List Profile) :=
  ∀ x y : Rank, (∀ p ∈ tests, winner x p = winner y p) →
    ∀ p, Proper p → winner x p = winner y p

theorem minimal (tests : List Profile) (ok : ∀ p ∈ tests, Proper p) :
    Identifies tests ↔ five ⊆ tests := by
  constructor
  · intro g z h
    apply Decidable.byContradiction
    intro no
    obtain ⟨x,y,d⟩ := isolated h
    have e : ∀ p ∈ tests, winner x p = winner y p :=
      fun p k => (d p (ok p k)).mpr (fun eq => no (eq ▸ k))
    exact (d z (proper h)).mp (g x y e z (proper h)) rfl
  · intro inc x y agree
    exact (complete x y).mp fun p k => agree p (inc k)

private theorem bound {xs ys : List Profile} (d : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.cons_subset.mp sub
    obtain ⟨e,n⟩ := List.nodup_cons.mp d
    have sub' : xs ⊆ ys.erase x := by
      intro y m
      have ne : y ≠ x := fun t => e (t ▸ m)
      exact (List.mem_erase_of_ne ne).mpr (b m)
    have z := ih n sub'
    rw [List.length_erase_of_mem a] at z
    have p := List.length_pos_of_mem a
    simp only [List.length_cons]
    omega

theorem lower (tests : List Profile) (ok : ∀ p ∈ tests, Proper p)
    (h : Identifies tests) : 5 ≤ tests.length :=
  bound (xs := five) (by decide) ((minimal tests ok).mp h)

end Panini.Whole.DeclOrders
