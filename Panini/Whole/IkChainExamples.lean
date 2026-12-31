import Panini.Whole.IkChainSearch

/-!
# Competing schedules on three vowels

Experiment only with the two rules of TimedIk, recomputing contact
after each step. This is not a claim that Sanskrit admits either
schedule for an arbitrary input. A theorem about the absence of
infinite histories does not determine an order of application.
-/

namespace Panini.Whole.IkChain
open Batch B126

def summaries (w : Form) := (search w).map fun r => (r.1.length,r.2)

def sameStart : Form := [.p .i,.p .i,.p .a]
def leftFirst : Form := [.p .y,.p .a]
def rightFirst : Form := [.p .i,.p .y,.p .a]

theorem summaries_iff (w u : Form) (n : Nat) :
    (n,u) ∈ summaries w ↔ ∃ ms, Derivation w ms u ∧ ms.length = n := by
  simp [summaries, List.mem_map, sound_complete]

/-- Structural evaluation up to a given number of edits, for reducing
closed tests in the kernel. It returns only finished histories. -/
def through : Nat → Form → List Result
  | 0, w => if choices w = [] then [([],w)] else []
  | k+1, w =>
    if choices w = [] then [([],w)]
    else (choices w).flatMap fun m => (through k m.target).map (prepend m)

theorem through_eq (w : Form) (n : Nat) (h : vowels w ≤ n) :
    through n w = search w := by
  induction n generalizing w with
  | zero =>
    have d : choices w = [] := by
      rw [stopped]
      intro m a
      have := decrease a
      omega
    rw [through,search,if_pos d,if_pos d]
  | succ k ih =>
    rw [through,search]
    split
    · rfl
    · have eq :
          (choices w).attach.flatMap (fun m => (search m.val.target).map (prepend m.val)) =
          (choices w).flatMap (fun m => (search m.target).map (prepend m)) := by
        rw [List.flatMap_def,List.flatMap_def,List.attach_map_val (f := fun m => (search m.target).map (prepend m))]
      rw [eq]
      rw [List.flatMap_def,List.flatMap_def]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro m mem
      have := decrease ((step_iff ..).mp mem)
      rw [ih _ (by omega)]

set_option maxHeartbeats 2000000 in
theorem two_orders : summaries sameStart = [(2,leftFirst),(1,rightFirst)] := by
  rw [summaries,← through_eq sameStart 3 (by decide)]
  decide +kernel

theorem different :
    ∃ ms ns, Derivation sameStart ms leftFirst ∧ Derivation sameStart ns rightFirst ∧
      leftFirst ≠ rightFirst ∧ ms.length = 2 ∧ ns.length = 1 := by
  obtain ⟨ms,f,a⟩ := (summaries_iff sameStart leftFirst 2).mp (by rw [two_orders]; simp)
  obtain ⟨ns,g,b⟩ := (summaries_iff sameStart rightFirst 1).mp (by rw [two_orders]; simp)
  exact ⟨ms,ns,f,g,by decide,a,b⟩

theorem exhaustive {ms u} (h : Derivation sameStart ms u) :
    (ms.length = 2 ∧ u = leftFirst) ∨ (ms.length = 1 ∧ u = rightFirst) := by
  have m := (summaries_iff ..).mpr ⟨ms,h,rfl⟩
  simpa [two_orders] using m

end Panini.Whole.IkChain
