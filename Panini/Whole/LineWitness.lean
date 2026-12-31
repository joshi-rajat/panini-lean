import Panini.Whole.LineQuiet

/-!
# Arbitrarily long invisible prefixes in complete engine runs

Use constructed t-initial inputs. Resolve each internal position
from the left, keeping printed as, and leave pause for last.
-/

namespace Panini.Whole.Line
open Integration

theorem lift (c : Cell) {s u n} (q : Quiet s n u) : Quiet (c :: s) n (c :: u) := by
  induction q with
  | nil => exact .nil _
  | @step s t u i n h e _ ih =>
    exact .step (i := i+1) (by rw [edit]; exact List.mem_map_of_mem h)
      (by rw [display,display,e]) ih

def dental : Entry := ⟨⟨.p .t,[.p .a,.p .p]⟩,Or.inl rfl⟩

def line (n : Nat) := initial (List.replicate (n+1) dental)

theorem sharp_prefix (n : Nat) : ∃ u, Quiet (line n) n u := by
  induction n with
  | zero => exact ⟨_,.nil _⟩
  | succ n ih =>
    obtain ⟨u,q⟩ := ih
    let c : Cell := ⟨dental,none⟩
    let d : Cell := ⟨dental,some "as"⟩
    have j : "as" ∈ changes (line n) := by
      rw [retains,line,List.replicate_succ]
      exact ⟨rfl,by decide⟩
    have h : d :: line n ∈ edit (c :: line n) 0 := by
      rw [edit,if_pos (by rfl)]
      exact List.mem_map_of_mem j
    rw [line,List.replicate_succ]
    exact ⟨_,.step h rfl (lift d q)⟩

theorem extend_quiet {s u n} (q : Quiet s n u) :
    ∃ tr t, Engine.Legal system s tr t ∧ n ≤ tr.length ∧
      ∀ a ∈ tr.take n, display a.2 = display s := by
  induction q with
  | nil s =>
    obtain ⟨tr,t,h⟩ := Engine.exists_legal system s
    exact ⟨tr,t,h,Nat.zero_le _,by simp⟩
  | @step s v u i n h e _ ih =>
    obtain ⟨tr,t,k,l,g⟩ := ih
    refine ⟨(i,v) :: tr,t,.step ((move ..).mpr h) k,Nat.succ_le_succ l,?_⟩
    rw [List.take_succ_cons]
    intro a m
    rcases List.mem_cons.mp m with rfl|j
    · exact e
    · exact (g a j).trans e

theorem invisible_run (n : Nat) :
    ∃ tr t, (tr,t) ∈ Engine.runs system (line n) ∧ tr.length = n+1 ∧
      (∀ a ∈ tr.take n, display a.2 = display (line n)) ∧ display t ≠ display (line n) := by
  obtain ⟨u,q⟩ := sharp_prefix n
  obtain ⟨tr,t,k,_,m⟩ := extend_quiet q
  refine ⟨tr,t,Engine.mem_runs.mpr k,?_,m,?_⟩
  · rw [length k,line,numbered,List.length_range,List.length_replicate]
  · intro e
    have h := (complete k).2
    rw [e] at h
    obtain ⟨j,g⟩ := final_letter (List.replicate (n+1) dental) (by simp)
    have l := g _ h
    rw [line,j] at l
    contradiction

end Panini.Whole.Line
