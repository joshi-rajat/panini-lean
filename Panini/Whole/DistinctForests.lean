import Panini.Whole.Canonical

/-!
# No repeated outputs in the executable list

Uniqueness of a given labelled history does not by itself exclude
duplicate enumeration. Prove that separately for any ranked system
without repeated moves, then project the stack runs down to forests.
-/

namespace Panini.Whole
open Integration

theorem distinct_runs {S R : Type} (g : Engine.System S R) (h : ∀ s, (g.next s).Nodup)
    (s : S) : (Engine.runs g s).Nodup := by
  unfold Engine.runs
  generalize g.rank s = d
  induction d generalizing s with
  | zero => rw [Engine.explore]; split <;> simp
  | succ d ih =>
    rw [Engine.explore]
    split
    · simp
    apply List.pairwise_flatMap.mpr
    constructor
    · intro m _
      apply List.pairwise_map.mpr
      refine (ih m.2).imp ?_
      intro a b ne e
      obtain ⟨q,j⟩ := Prod.mk.inj e
      exact ne (Prod.ext (List.cons.inj q).2 j)
    · refine (h s).imp ?_
      intro a b ne p x q y e
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp x
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp y
      exact ne (List.cons.inj (Prod.mk.inj e).1).1

namespace Nested

theorem moves_distinct (u : Context) (s : State) : (next u s).Nodup := by
  cases s with
  | done => exact List.nodup_nil
  | active st xs =>
    match st with
    | [] | [_] => simp [next,merge]
    | b :: a :: ls =>
      by_cases p : eligible u a b = true <;>
        cases xs <;> simp [next,merge,p,advance]

theorem distinct (u : Context) (xs : List Token) : (parses u xs).Nodup := by
  apply List.pairwise_filterMap.mpr
  refine (distinct_runs (parser u) (moves_distinct u) (.active [] xs)).imp ?_
  rintro ⟨tr,s⟩ ⟨fr,t⟩ ne b h c k e
  cases s <;> cases t <;> simp at h k
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (h.trans (e.trans k.symm))
  exact ne rfl

theorem distinct_forests (u : Context) (xs : List Token) :
    ((parses u xs).map Prod.snd).Nodup := by
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp_of_mem ?_ (distinct u xs)
  rintro ⟨a,x⟩ ⟨b,y⟩ p q ne e
  change x = y at e
  subst y
  exact ne (Prod.ext (unique_history p q) rfl)

end Nested
end Panini.Whole
