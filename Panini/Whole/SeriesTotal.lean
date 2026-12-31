import Panini.Whole.SeriesCount

/-!
# Count complete explanations, retaining distinct lexical choices

A position in an explanation records which group acts. The verb fixes
the predicate. Identities, exact large cardinalities and times inside
the present interval are deliberately not counted.
-/

namespace Panini.Whole.Series
open Hearing
open Sight (Side Sentence Participant)

def explanations (w : Sentence) (ws : List Sentence) :=
  (observed w ws).flatMap fun p => (histories p (w::ws)).map (p,·)

theorem exact (p : Pair) (l : List Side) (w : Sentence) (ws : List Sentence) :
    (p,l) ∈ explanations w ws ↔ ∃ x y, Shared x y p ∧ Tells x y (w::ws) l := by
  simp only [explanations,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨p,h,l,f,rfl,rfl⟩
    exact ⟨_,_,sample_pair _,(history (sample_pair _) ..).mp f⟩
  · rintro ⟨x,y,s,h⟩
    exact ⟨p,(readings s ..).mpr ((coherent ..).mp ⟨_,h⟩),l,(history s ..).mpr h,rfl,rfl⟩

theorem distinct_explanations (w : Sentence) (ws : List Sentence) :
    (explanations w ws).Nodup := by
  rw [explanations,List.Nodup,List.pairwise_flatMap]
  constructor
  · intro p _
    rw [List.pairwise_map]
    exact List.Pairwise.imp (by intro x y ne eq; exact ne (Prod.mk.inj eq).2)
      (unique_histories _ _)
  · apply List.Pairwise.imp _ (distinct w ws)
    intro a b ne x hx y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact fun e => ne (Prod.mk.inj e).1

def total (w : Sentence) (ws : List Sentence) :=
  ((observed w ws).map fun p => if free p then 2 ^ (ws.length+1) else 1).sum

-- connects: Panini.Whole.SeriesRead | Panini.Whole.SightTest | fast | Each surviving lexical pair contributes either one sequence or every possible sequence of agent assignments.
theorem fast (w : Sentence) (ws : List Sentence) :
    (explanations w ws).length = total w ws := by
  rw [explanations,List.length_flatMap,total]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p h
  rw [List.length_map,count p _ ((observe ..).mp h)]
  rfl

def outward : Sentence := ("rājā","bālam","paśyati")
def back : Sentence := ("rājānam","bālaḥ","paśyati")
def kingBoy : Pair := ((.alternating (.anStem .king),.sg),(.ordinary "bāla" .masc,.sg))

set_option maxHeartbeats 1200000 in
theorem examples :
    total outward [] = 2 ∧ total back [] = 3 ∧
    explanations outward [back] = [(kingBoy,[.first,.second])] ∧
    total dual [dual] = 8 ∧ observed dual [back] = [] := by decide +kernel

end Panini.Whole.Series
