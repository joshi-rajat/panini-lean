import Panini.Whole.ApproachSurface

/-!
# Totality and exact size of the resulting language

Termination follows from finite traversals of the supplied lists,
the bounded sequence of passes and the structurally terminating
subroutines. No search budget or history truncation is used.
-/

namespace Panini.Whole.Approach

def Variable (s : Stem) :=
  cluster s = false ∧ Khar.group s.first ∈ [Khar.Class.hiss,.back,.lip]

theorem sizes (x : Query) :
    (texts x).length ∈ [1,2,4,8] ∧
    ((texts x).length = 8 ↔ Variable x.subject ∧ Variable x.patient ∧ x.pre.word = "pra") := by
  have j : (lastTable x.pre).length = 2 ↔ x.pre.word = "pra" := by
    unfold lastTable
    split <;> simp_all
  rw [texts,(product ..).2,show Variable x.subject ↔ _ from (multiple x.subject).symm,
    show Variable x.patient ↔ _ from (multiple x.patient).symm,← j]
  rcases one_two (small x.subject) with a|a <;>
    rcases one_two (small x.patient) with b|b <;>
    rcases one_two (lastSmall x.pre) with c|c <;> rw [a,b,c] <;> decide

theorem continues (x : Query) (t : Words) (h : Evidence x t) :
    ∃ w, Says x t w := by
  obtain ⟨k,rfl⟩ := (evidence ..).mp h
  have nonempty : texts x ≠ [] := by
    intro e
    have z := (sizes x).1
    rw [e] at z
    contradiction
  obtain ⟨w,u⟩ := List.exists_mem_of_ne_nil _ nonempty
  exact ⟨w,(surface _ _ h _).mp (by rwa [computed _ k])⟩

def grammar (a : Bool) : Pass Query Words String where
  accepts := Valid
  allows := Permits
  run := run a
  checked := exact a
  progress x := by
    constructor
    · intro h
      have j := (evidence x (expected x)).mpr ⟨h,rfl⟩
      obtain ⟨w,k⟩ := continues _ _ j
      exact ⟨_,w,j,k⟩
    · exact fun ⟨t,_,e,_⟩ => ((evidence x t).mp e).1

theorem words (a : Bool) (x : Query) (h : Valid x) :
    (grammar a).outputs x = texts x := by
  simp [Pass.outputs,grammar,run,accepted a x h,computed x h,Function.comp_def]

theorem invalid (a : Bool) (x : Query) (h : ¬ Valid x) : (grammar a).outputs x = [] := by
  simp [Pass.outputs,grammar,run,rejected a x h]

theorem sentence_iff (a : Bool) (x : Query) (w : String) :
    w ∈ (grammar a).outputs x ↔ Valid x ∧ w ∈ texts x := by
  by_cases h : Valid x
  · simp [words a x h,h]
  · simp [invalid a x h,h]

theorem count (a : Bool) (x : Query) :
    let ws := (grammar a).outputs x
    ws.Nodup ∧ ws.length ∈ [0,1,2,4,8] ∧
    (ws.length = 8 ↔ Valid x ∧ Variable x.subject ∧ Variable x.patient ∧ x.pre.word = "pra") := by
  dsimp only
  by_cases h : Valid x
  · rw [words _ _ h]
    exact ⟨(product ..).1,List.mem_cons_of_mem 0 (sizes x).1,
      (sizes x).2.trans (and_iff_right h).symm⟩
  · simp [invalid a x h,h]

end Panini.Whole.Approach
