import Panini.Whole.VerseTally

namespace Panini.Whole.Verse.Examples
open Batch Certified Repetition

def particle (p : Particle) (connected : Bool := true) : Token :=
  .particle ⟨p,List.replicate (B132.nuclei (key p)) .anudatta,connected⟩

def mixed (n : Nat) : Verse :=
  ⟨[particle .pra,particle .sam,particle .upa false,particle .upa,particle .ud],.rc,n⟩

def identicalWords (b : Bool) : Verse :=
  ⟨[particle .pra b,.fixed "pra",particle .pra b],.rc,4⟩

theorem mixed_positions :
    indices (mixed 7) = [] ∧
    indices (mixed 8) = [0,1,3,4] ∧
    indices (mixed 9) = [2] ∧
    indices (mixed 10) = [] ∧
    indices {mixed 8 with metre := .sloka} = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem actual :
    search.outputs (mixed 8) =
      [["prapra","sam","upa","upa","ud"],
       ["pra","saMsam","upa","upa","ud"],
       ["pra","sam","upa","upopa","ud"],
       ["pra","sam","upa","upa","udud"]] ∧
    search.outputs (mixed 9) = [["pra","sam","upa","upa","upa","ud"]] := by
  exact ⟨rfl,rfl⟩

theorem boundaries :
    indices (identicalWords true) = [0,2] ∧
    indices (identicalWords false) = [0,2] ∧
    (search.outputs (identicalWords false)).eraseDups.length = 1 ∧
    (search.outputs (identicalWords true)).eraseDups.length = 2 ∧
    ((search.outputs (identicalWords true)).map String.join).eraseDups.length = 1 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.Verse.Examples
