import Panini.Whole.SeriesHistory

/-!
# Counting without enumerating exponentially many histories

Within any one supported pair the agent is either forced at every
position, or freely reversible at every position. Looking at a second
clause can still disambiguate two different lexical analyses.
-/

namespace Panini.Whole.Series
open Hearing
open Sight (Side Sentence Participant)

theorem predicate (x y : Participant) (u : Sentence) (a b : Side) (e f : Sight.Event)
    (h : u ∈ Sight.run (scene x y e) a) (k : u ∈ Sight.run (scene x y f) b) :
    e = f := by
  obtain ⟨_,⟨_,_,_,s⟩,_⟩ := (Sight.exact ..).mp h
  obtain ⟨_,⟨_,_,_,t⟩,_⟩ := (Sight.exact ..).mp k
  exact ((Sight.identifies ..).mp (s.symm.trans t)).1

theorem options {x y : Participant} {p : Pair} (s : Shared x y p)
    (u : Sentence) (a : Side) {e : Sight.Event} (t : u ∈ Sight.run (scene x y e) a) :
    roles p u = Sight.analyses (scene x y e) u := by
  have g (b : Side) : ((parse u).any fun r => pair r == p && r.agent == b) =
      (Sight.run (scene x y e) b).contains u := by
    rw [Bool.eq_iff_iff,List.contains_iff_mem]
    simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq,← option_iff,clause s]
    exact ⟨fun ⟨f,k⟩ => (predicate _ _ _ _ _ _ _ t k).symm ▸ k,fun d => ⟨_,d⟩⟩
  exact congrArg (fun f => List.filter f sides) (funext g)

def free (p : Pair) :=
  Sight.reversible (scene (person 1 p.1) (person 2 p.2) .see)

-- connects: Panini.Whole.HearingParse | Panini.Whole.SightTest | width | The verb uniquely determines the predicate and the noun pair decides whether every role can reverse.
theorem width (p : Pair) (u : Sentence) (h : ∃ a, a ∈ roles p u) :
    (roles p u).length = if free p then 2 else 1 := by
  obtain ⟨a,t⟩ := h
  obtain ⟨e,k⟩ := (clause (sample_pair p) u a).mp t
  have z := options (sample_pair p) u a k
  have d : roles p u = sides ↔ free p = true := by
    rw [z]
    exact Sight.every _ _ _ k
  by_cases e : free p = true
  · rw [if_pos e,d.mpr e]; rfl
  · rw [if_neg e]
    have n := mt d.mp e
    clear z d k
    unfold roles sides at *
    generalize (fun i => (parse u).any fun r => pair r == p && r.agent == i) = f at *
    cases h : f .first <;> cases g : f .second <;> simp [h,g] at t n ⊢

theorem step (p : Pair) (u : Sentence) (us : List Sentence) :
    (histories p (u::us)).length = (roles p u).length * (histories p us).length := by
  rw [histories,List.length_flatMap]
  simp only [List.length_map,List.map_const',List.sum_replicate_nat]

theorem count (p : Pair) (ws : List Sentence)
    (h : ∀ u ∈ ws, ∃ a, a ∈ roles p u) :
    (histories p ws).length = if free p then 2 ^ ws.length else 1 := by
  induction ws with
  | nil => simp [histories]
  | cons u us ih =>
    obtain ⟨k,t⟩ := List.forall_mem_cons.mp h
    rw [step,width p u k,ih t]
    cases e : free p <;> simp [Nat.pow_succ,Nat.mul_comm]

end Panini.Whole.Series
