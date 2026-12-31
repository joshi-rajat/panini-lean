import Panini.Whole.VipsaGrid
import Panini.Whole.Capacity

/-!
# Realizing arbitrarily many different subject stems in one clause
-/

namespace Panini.Whole.Vipsa

def subjects (x : Scene) (w : String) :=
  Unknown.unique ((parse x w).map Prod.snd)

theorem proposed (x : Scene) (w s : String) :
    s ∈ subjects x w ↔ ∃ k ts, Expresses ⟨x,s,ts⟩ k w := by
  simp [subjects,List.mem_map,inverse false,language]

namespace Grid
open Batch

def rest (n i : Nat) := 2 * (n - (i+1))
def key (n i : Nat) : Key := ⟨i,.quality,stem (rest n i)⟩
def facts (n : Nat) : Scene :=
  ⟨[0,1],(List.range n).flatMap fun i => [(key n i,0),(key n i,1)]⟩
def word (n : Nat) := blocks (2*n) ++ "gaḥ"

theorem covers {i n : Nat} (a : i < n) : Covers (facts n) (key n i) := by
  refine ⟨.inr rfl,⟨0,by simp [facts],1,by simp [facts],by decide⟩,?_⟩
  intro j h
  refine List.mem_flatMap.mpr ⟨i,List.mem_range.mpr a,?_⟩
  simp [facts] at h
  rcases h with rfl | rfl <;> simp

theorem joined {i n : Nat} (a : i < n) :
    display (base i) (base (rest n i)) = word n := by
  have t : base i ++ "o" = blocks (i+1) := by rw [add,base,String.append_assoc]; rfl
  have u (k : Nat) : base k ++ "aḥ" = blocks k ++ "gaḥ" := by
    rw [base,String.append_assoc]; rfl
  rw [display,t,u,← String.append_assoc,← String.append_assoc,plus,plus,word]
  have e : i+1+(i+1)+rest n i = 2*n := by unfold rest; omega
  rw [e]

theorem member {i n : Nat} (a : i < n) : stem i ∈ subjects (facts n) (word n) := by
  obtain ⟨xs,t⟩ := spells i
  rw [proposed]
  refine ⟨key n i,List.replicate (B132.nuclei (Grammar.Phonemes.slp xs)) .anudatta,
    ⟨covers a,rfl,⟨xs,t,List.length_replicate.symm⟩,soft i,soft _⟩,base i,base (rest n i),
    accepted _,accepted _,(joined a).symm⟩

theorem lower (n : Nat) : n ≤ (subjects (facts n) (word n)).length := by
  have nd : ((List.range n).map stem).Nodup :=
    List.Pairwise.map _ (fun _ _ h e => h (different e)) List.nodup_range
  have j : (List.range n).map stem ⊆ subjects (facts n) (word n) := by
    intro s u
    obtain ⟨i,l,rfl⟩ := List.mem_map.mp u
    exact member (List.mem_range.mp l)
  simpa using Capacity.bound_by_cover nd _ j

end Grid
end Panini.Whole.Vipsa
