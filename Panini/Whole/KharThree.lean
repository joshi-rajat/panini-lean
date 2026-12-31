import Panini.Whole.KharNeed

/-!
# Three positive observations suffice exactly in four behaviors
-/

namespace Panini.Whole.Khar

def examples (s : Behavior) : Data :=
  [(witness .breath,if s.special then 'ḫ' else 's'),
   (witness .cluster,if s.overlap = .hiss then 's' else 'ḥ'),
   (if s.overlap = .hiss then (witness .hiss,'ḥ') else (witness .both,'s'))]

theorem consistent (p : Rank) (m : Maximal (behavior p).overlap) :
    Fits p (examples (behavior p)) := by
  intro i z h
  rw [writes]
  generalize behavior p = s at *
  obtain ⟨o,b⟩ := s
  rcases m with rfl | rfl <;> cases b <;>
    simp only [examples,if_true,if_false,List.mem_cons,List.not_mem_nil,or_false] at h
  all_goals rcases h with h|h|h <;> cases h <;> decide

theorem covers (s : Behavior) (m : Maximal s.overlap) : Enough s (log (examples s)) := by
  intro u
  obtain ⟨o,b⟩ := s
  rcases m with rfl | rfl <;> cases b <;> cases u <;> decide

theorem three (p : Rank) :
    (∃ xs, Forces p xs) ↔ Maximal (behavior p).overlap := by
  constructor
  · rintro ⟨_,h⟩
    exact ceiling h
  · intro m
    exact ⟨_,(determines (consistent p m)).mpr ⟨m,covers _ m⟩⟩

theorem sharp (p : Rank) (m : Maximal (behavior p).overlap) :
    Forces p (examples (behavior p)) ∧ (examples (behavior p)).length = 3 ∧
      ∀ xs, Forces p xs → 3 ≤ xs.length :=
  ⟨(determines (consistent p m)).mpr ⟨m,covers _ m⟩,rfl,fun _ => minimum⟩

theorem count :
    (ten.filter fun b => b.overlap == .hiss || b.overlap == .bothHiss).length = 4 :=
  by decide

end Panini.Whole.Khar
