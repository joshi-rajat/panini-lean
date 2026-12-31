import Panini.Whole.PrefixStack
import Panini.Whole.StackOrder

/-!
# Enumerating jointly legal classifications around one root

Walk outwards from the root, remembering only whether the preceding
position on this walk still admits an ordinary verbal particle.
The reference checks every intervening span of every verbal particle.
-/

namespace Panini.Whole.Stack
open Batch Certified.Particles
open B017 (Register)

def Suits (a : Action) (b : Bool) : List Token → List Bool → Prop
  | [], [] => True
  | x :: xs, v :: vs => Legal a b x v ∧ Suits a b xs vs
  | _, _ => False

def extend (v : Bool) (d : Bool) (ts : List (List Bool)) :=
  if d then ts.map (v :: ·) else []

/-- The executable calls a recursive branch only if the local gate is open. -/
def paths (r : Register) (a : Action) (b : Bool) : Bool → List Token → List (List Bool)
  | _, [] => [[]]
  | live, x :: xs =>
    (if (live || r == .vedic) && allow a b x true then
        (paths r a b true xs).map (true :: ·) else []) ++
    (if allow a b x false then (paths r a b false xs).map (false :: ·) else [])

theorem paths_step (r : Register) (a : Action) (b live : Bool) (x : Token) (xs : List Token) :
    paths r a b live (x :: xs) =
      extend true ((live || r == .vedic) && allow a b x true) (paths r a b true xs) ++
      extend false (allow a b x false) (paths r a b false xs) := by rw [paths]; rfl

theorem extended (v d : Bool) (ts : List (List Bool)) (vs : List Bool) :
    vs ∈ extend v d ts ↔ d = true ∧ ∃ t ∈ ts, vs = v :: t := by
  cases d <;> simp [extend,eq_comm]

theorem paths_iff (r : Register) (a : Action) (b live : Bool) (xs : List Token) (vs : List Bool) :
    vs ∈ paths r a b live xs ↔
      Suits a b xs vs ∧ (r = .vedic ∨ Ordered live vs) := by
  induction xs generalizing live vs with
  | nil => cases vs <;> simp [paths,Suits,Ordered]
  | cons x xs ih =>
    cases vs with
    | nil => simp [paths_step,extended,Suits]
    | cons v vs =>
      cases v <;> cases r <;> cases live <;>
        simp [paths_step,extended,Suits,Ordered,allow_iff,ih,and_assoc]

theorem disjoint (p q : Bool) {u v : List (List Bool)}
    (i : u.Nodup) (j : v.Nodup) :
    (extend true p u ++ extend false q v).Nodup := by
  apply List.pairwise_append.mpr
  refine ⟨?_,?_,?_⟩
  · cases p
    · simp [extend]
    · exact List.pairwise_map.mpr (List.Pairwise.imp (fun h e => h (List.cons.inj e).2) i)
  · cases q
    · simp [extend]
    · exact List.pairwise_map.mpr (List.Pairwise.imp (fun h e => h (List.cons.inj e).2) j)
  · intro x h y k
    obtain ⟨_,_,_,rfl⟩ := (extended ..).mp h
    obtain ⟨_,_,_,rfl⟩ := (extended ..).mp k
    simp

theorem unique (r : Register) (a : Action) (b live : Bool) (xs : List Token) :
    (paths r a b live xs).Nodup := by
  induction xs generalizing live with
  | nil => simp [paths]
  | cons x xs ih =>
    rw [paths_step]
    exact disjoint _ _ (ih true) (ih false)

def solve (r : Register) (a : Action) (b : Bool) := paths r a b b

def Valid (r : Register) (a : Action) (b : Bool) (xs : List Token) (vs : List Bool) :=
  Suits a b xs vs ∧ Spans r b vs

-- connects: Panini.Whole.PrefixStack | Panini.Whole.StackOrder | exact | Enumerate all readings for one side of a root, checking the position of every verbal particle.
theorem exact (r : Register) (a : Action) (b : Bool) (xs : List Token) (vs : List Bool) :
    vs ∈ solve r a b xs ↔ Valid r a b xs vs := by
  rw [solve,paths_iff,Valid,ordered_iff]
  cases r
  · simp
  · simp [vedic]

end Panini.Whole.Stack
