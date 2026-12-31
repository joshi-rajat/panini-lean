import Panini.Whole.LineKeep

/-!
# All complete derivations of the line

An edge resolution is an atomic move at this level. Its own finite
internal stages are the earlier Ru and Khar passes. The list of
unresolved positions supplies the exact remaining number of moves.
-/

namespace Panini.Whole.Line
open Integration

def next (s : State) := (pending s).flatMap fun i => (edit s i).map (i,·)

theorem move (s t : State) (i : Nat) : (i,t) ∈ next s ↔ t ∈ edit s i := by
  simp only [next,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,_,k,rfl,rfl⟩
    exact k
  · exact fun h => ⟨i,(possible ..).mpr ⟨_,h⟩,_,h,rfl,rfl⟩

theorem stop (s : State) : next s = [] ↔ pending s = [] := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro k
    obtain ⟨i,m⟩ := List.exists_mem_of_ne_nil _ k
    obtain ⟨t,y⟩ := (possible ..).mp m
    exact List.ne_nil_of_mem ((move ..).mpr y) h
  · intro h
    simp [next,h]

def system : Engine.System State Nat where
  next := next
  rank s := (pending s).length
  decreases s i t h := by
    rw [decreases ((move ..).mp h)]
    omega

abbrev Trace := Engine.Trace State Nat

theorem no_loop (states : Nat → State) :
    ¬∀ n, ∃ i, states (n+1) ∈ edit (states n) i := by
  intro h
  apply Engine.no_infinite_path system states
  intro n
  obtain ⟨i,m⟩ := h n
  exact ⟨i,(move ..).mpr m⟩

theorem complete {s t : State} {tr : Trace} (h : Engine.Legal system s tr t) :
    (tr.map Prod.fst).Perm (pending s) ∧ display t ∈ texts s := by
  induction h with
  | stop e =>
    have k := (stop _).mp e
    rw [finish _ k,k]
    exact ⟨List.Perm.refl _,List.mem_singleton.mpr rfl⟩
  | step h _ ih =>
    have j := (move ..).mp h
    exact ⟨(ih.1.cons _).trans (moves j).symm,step j ih.2⟩

theorem length {s t : State} {tr : Trace} (h : Engine.Legal system s tr t) :
    tr.length = (pending s).length := by
  simpa using (complete h).1.length_eq

end Panini.Whole.Line
