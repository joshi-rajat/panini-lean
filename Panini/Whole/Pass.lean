import Std

/-!
# Composing executable stages without silently dropping a branch

A pass describes the permitted input domain and a relation to a recorded
decision and an output. The two proof obligations concern **all** inputs,
including rejected ones. Exactness alone would permit a valid input to
get stuck. Progress also has to be shown, at every handoff.

All runs are finite Lean lists. In a chain the number of passes is fixed
by its type, with no fuel cut-off. This is for acyclic stages. A recursive
rule system must meet a separate termination obligation before it can
implement a pass.
-/

namespace Panini.Whole

structure Pass (I T O : Type) where
  accepts : I → Prop
  allows : I → T → O → Prop
  run : I → List (T × O)
  checked : ∀ i t o, (t,o) ∈ run i ↔ allows i t o
  progress : ∀ i, accepts i ↔ ∃ t o, allows i t o

namespace Pass
variable {I T M U O : Type}

def outputs (p : Pass I T O) (i : I) : List O := (p.run i).map Prod.snd

theorem realizes (p : Pass I T O) (i : I) (o : O) :
    o ∈ p.outputs i ↔ ∃ t, p.allows i t o := by
  simp [outputs, List.mem_map, p.checked]

theorem productive (p : Pass I T O) (i : I) : p.accepts i ↔ p.run i ≠ [] := by
  rw [p.progress]
  simp only [← p.checked]
  cases p.run i with
  | nil => simp
  | cons h s => exact iff_of_true ⟨h.1,h.2,by simp⟩ (by simp)

/-- Universally quantified: one successful continuation cannot excuse
a different licensed intermediate with no continuation. -/
def Feeds (p : Pass I T M) (q : Pass M U O) :=
  ∀ i t m, p.allows i t m → q.accepts m

def chain (p : Pass I T M) (q : Pass M U O) (safe : p.Feeds q) :
    Pass I (T × M × U) O where
  accepts := p.accepts
  allows i path o := p.allows i path.1 path.2.1 ∧ q.allows path.2.1 path.2.2 o
  run i := (p.run i).flatMap fun (t,m) =>
    (q.run m).map fun (u,o) => ((t,m,u),o)
  checked := by
    rintro i ⟨t,m,u⟩ o
    simp only [List.mem_flatMap, List.mem_map, Prod.exists, Prod.mk.injEq,
      p.checked, q.checked]
    constructor
    · rintro ⟨_,_,h,_,_,k,⟨rfl,rfl,rfl⟩,rfl⟩
      exact ⟨h,k⟩
    · rintro ⟨h,k⟩
      exact ⟨t,m,h,u,o,k,⟨rfl,rfl,rfl⟩,rfl⟩
  progress := by
    intro i
    rw [p.progress]
    constructor
    · rintro ⟨t,m,h⟩
      obtain ⟨u,o,k⟩ := (q.progress m).mp (safe i t m h)
      exact ⟨(t,m,u),o,h,k⟩
    · rintro ⟨⟨t,m,u⟩,o,h,_⟩
      exact ⟨t,m,h⟩

theorem continues (p : Pass I T M) (q : Pass M U O) (safe : p.Feeds q)
    {i t m} (prefixRun : (t,m) ∈ p.run i) :
    ∃ u o, ((t,m,u),o) ∈ (p.chain q safe).run i := by
  have first := (p.checked i t m).mp prefixRun
  obtain ⟨u,o,last⟩ := (q.progress m).mp (safe i t m first)
  exact ⟨u,o,((p.chain q safe).checked _ _ _).mpr ⟨first,last⟩⟩

theorem outputs_chain (p : Pass I T M) (q : Pass M U O) (safe : p.Feeds q) (i : I) :
    (p.chain q safe).outputs i = (p.outputs i).flatMap q.outputs := by
  simp [outputs, chain, List.map_flatMap, List.flatMap_map, Function.comp_def]

end Pass
end Panini.Whole
