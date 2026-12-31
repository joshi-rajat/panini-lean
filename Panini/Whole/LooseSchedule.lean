import Panini.Whole.LooseTransfer

/-!
# A concrete schedule for an arbitrary expansion

Grant each episode a single tick, retain the order of the specified
actions and start the principal motion later. A run may have any
positive length. The bounds are proved against every individual tick.
-/

namespace Panini.Whole.Loose
open Bhuj
open Group (Part part flatten expand)

def ticks (a : Act) (s n : Nat) := (List.range' s n).map (episode a)

theorem advance (a : Act) (s n : Nat) :
    ticks a s (n+1) = episode a s :: ticks a (s+1) n := by
  simp [ticks,List.range'_succ]

theorem line (a : Act) (s n : Nat) :
    Linked (episode a s) (ticks a (s+1) n) := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih => rw [advance,Linked]; exact ⟨rfl,ih _⟩

def stretch (t : Nat) (p : Part) : Block :=
  {head := episode p.act t,tail := ticks p.act (t+1) p.extra,
   tones := [.udatta,.anudatta]}

theorem projects (t : Nat) (p : Part) : part (stretch t p) = p := by
  cases p
  simp [part,stretch,episode,ticks]

theorem onsetTime (t n : Nat) (p : Part) (h : t + p.extra < n) :
    Eligible (journey n) (stretch t p) := by
  have v : entry p.act ∈ row (journey n).book p.act := by
    cases p.act <;> simp [row,journey]
  have z : events (stretch t p) = ticks p.act t (p.extra+1) := (advance ..).symm
  refine ⟨v,⟨line ..,?_⟩,⟨rfl,?_⟩,?_,?_,?_⟩
  · rw [z]
    intro e m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    exact ⟨rfl,rfl,Nat.le_refl _⟩
  · rw [z]
    intro _ e m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    rfl
  · unfold Before
    rw [z]
    intro e m
    obtain ⟨i,r,rfl⟩ := List.mem_map.mp m
    have b : i < t + (p.extra + 1) := by
      simp [List.mem_range'] at r
      omega
    exact ⟨rfl,show i < n by omega⟩
  · simp [stretch]
  · simp [stretch]

def place : Nat → List Part → List Block
  | _,[] => []
  | t,p :: ps => stretch t p :: place (t + p.extra + 1) ps

theorem scheduled (t n : Nat) (ps : List Part) (v : t + (flatten ps).length ≤ n) :
    (place t ps).map part = ps ∧ Accepts (journey n) (place t ps) := by
  induction ps generalizing t with
  | nil => exact ⟨rfl,valid_journey _,by simp [place]⟩
  | cons p ps ih =>
    have h : t + (p.extra + 1 + (flatten ps).length) ≤ n := by
      simpa only [flatten,List.flatMap_cons,List.length_append,expand,List.length_replicate] using v
    have j := ih (t+p.extra+1) (by omega)
    rw [place,List.map_cons,projects,j.1]
    exact ⟨rfl,valid_journey _,List.forall_mem_cons.mpr
      ⟨onsetTime _ _ _ (by omega),j.2.2⟩⟩

def timed (ps : List Part) : Scene := ⟨journey (flatten ps).length,place 0 ps⟩

theorem realizing (ps : List Part) :
    (timed ps).blocks.map part = ps ∧ Accepts (timed ps).main (timed ps).blocks :=
  scheduled _ _ _ (by omega)

end Panini.Whole.Loose
