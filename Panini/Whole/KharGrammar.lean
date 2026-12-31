import Panini.Whole.KharPlace

/-!
# All attainable edge outputs for a chosen ranking
-/

namespace Panini.Whole.Khar
open Batch

abbrev Path := Rule × Mark

def run (p : Rank) (i : Window) : List (Path × Char) :=
  let b := resolve p i
  b.2.map fun m => ((b.1,m),realize i.right m)

def Permits (p : Rank) (i : Window) (q : Path) (z : Char) :=
  Wins p i q.1 q.2 ∧ Realized i.right z q.2

theorem exact (p : Rank) (i : Window) (q : Path) (z : Char) :
    (q,z) ∈ run p i ↔ Permits p i q z := by
  obtain ⟨r,m⟩ := q
  simp only [run,Permits,← maximal,← letter_iff,List.mem_map,Prod.mk.injEq]
  exact ⟨fun ⟨_,h,⟨j,rfl⟩,e⟩ => ⟨⟨j,h⟩,e.symm⟩,fun ⟨⟨j,h⟩,e⟩ => ⟨_,h,⟨j,rfl⟩,e.symm⟩⟩

theorem productive (p : Rank) (i : Window) :
    run p i ≠ [] ↔ Ru.zone (some i.right) = .hard := by
  rw [(inventory _).1]
  change run p i ≠ [] ↔ i.cls ≠ .other
  simp only [run,resolved,ne_eq,List.map_eq_nil_iff]
  obtain ⟨o,b⟩ := behavior p
  cases o <;> cases b <;> cases i.cls <;> cases i.cluster <;> decide

def grammar (p : Rank) : Pass Window Path Char where
  accepts i := Ru.zone (some i.right) = .hard
  allows := Permits p
  run := run p
  checked := exact p
  progress i := by
    rw [← productive p]
    simp only [← exact p]
    constructor
    · intro h
      obtain ⟨⟨q,z⟩,k⟩ := List.exists_mem_of_ne_nil _ h
      exact ⟨q,z,k⟩
    · rintro ⟨q,z,k⟩
      exact List.ne_nil_of_mem k

theorem writes (p : Rank) (i : Window) :
    (grammar p).outputs i = (forecast (behavior p) i.cls i.cluster).2.map (realize i.right) := by
  simp [grammar,Pass.outputs,run,resolved,List.map_map,Function.comp_def]

theorem identifies (p : Rank) (i : Window) (m : Mark) :
    realize i.right m ∈ (grammar p).outputs i ↔ m ∈ (forecast (behavior p) i.cls i.cluster).2 := by
  simp [writes,List.mem_map,recover]

end Panini.Whole.Khar
