import Panini.Whole.GroupTally

/-!
# Which groupings explain the fully pronounced gerund sequence?

The negative direction works for every accepted scene. For the
positive direction supply witnesses in order on consecutive ticks.
The contours on these witnesses specify the input to the accent
check only. The comparison forgets all accents.
-/

namespace Panini.Whole.Group
open Bhuj

theorem says (bs : List Block) (h : Short (bs.map part)) :
    render bs (List.replicate bs.length .gerund) = heardText (flatten (bs.map part)) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have k : b.tail.length ≤ 1 := h _ (.head _)
    rw [List.length_cons,List.replicate_succ,render,ih (fun p m => h p (.tail _ m))]
    simp only [flatten,List.map_cons,List.flatMap_cons,expand,part,sounded,suffix,say,
      frequent]
    cases j : b.tail with
    | nil => simp [heardText,String.join]
    | cons f l =>
      rw [j,List.length_cons] at k
      have m : l = [] := List.length_eq_zero_iff.mp (by omega)
      subst l
      simp [heardText,String.join,String.append_assoc]

def place : Nat → List Part → List Block
  | _,[] => []
  | t,p :: ps => prior p.act t (decide (p.extra = 1)) :: place (t+p.extra+1) ps

theorem placement (t n : Nat) (ps : List Part) (v : Short ps)
    (k : t + (flatten ps).length < n) :
    (place t ps).map part = ps ∧ Accepts (journey n) (place t ps) := by
  induction ps generalizing t with
  | nil => exact ⟨rfl,valid_journey _,by simp [place]⟩
  | cons p ps ih =>
    have r := v p (.head _)
    have h : t + (p.extra + 1 + (flatten ps).length) < n := by
      simpa only [flatten,List.flatMap_cons,List.length_append,expand,List.length_replicate] using k
    have z := ih (t+p.extra+1) (fun a m => v a (.tail _ m)) (by omega)
    have a : part (prior p.act t (decide (p.extra = 1))) = p := by
      obtain ⟨a,i⟩ := p
      change i ≤ 1 at r
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl
    rw [place,List.map_cons,a,z.1]
    exact ⟨rfl,valid_journey _,List.forall_mem_cons.mpr
      ⟨valid_prior _ _ _ _ (by omega),z.2.2⟩⟩

theorem explains (as : List Act) (ps : List Part) :
    Fits as ps (heardText as) ↔ flatten ps = as ∧ Short ps := by
  constructor
  · rintro ⟨x,bs,cs,rfl,rfl,h⟩
    obtain ⟨k,f⟩ := (normal ..).mp h
    have q := visible (heard bs)
    rw [f] at q
    exact ⟨(forget (safe k)).symm,((bound k).2.mp q).1⟩
  · rintro ⟨rfl,m⟩
    obtain ⟨j,k⟩ := placement 0 ((flatten ps).length+1) ps m (by omega)
    refine ⟨_,_,_,(forget k).trans (congrArg flatten j),j,
      (normal ..).mpr ⟨continues _ _ k,?_⟩⟩
    rw [says _ (j.symm ▸ m),j]

end Panini.Whole.Group
