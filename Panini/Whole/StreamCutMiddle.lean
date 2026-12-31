import Panini.Whole.StreamCutFrame

/-!
# Two legal boundaries can be used together

A start is incompatible with every nonempty suffix of an end and
conversely. We check the finite inventory, then remove every bound on
the length and content of the middle. Neither outer string must itself
be a sentence.
-/

namespace Panini.Whole.StreamCut
open Integration

def tails : Text → List Text
  | [] => []
  | a::xs => (a::xs) :: tails xs

theorem covers {s : Text} (h : s ≠ []) (xs : Text) : s ∈ tails (xs ++ s) := by
  induction xs with
  | nil => cases s <;> simp_all [tails]
  | cons a xs ih => exact List.mem_cons_of_mem _ ih

def separate (u v : Text) :=
  (tails v).all fun w => !(u.isPrefixOf w || w.isPrefixOf u)

theorem split_check {p e : Text} (a : Initial p) (h : Final e) :
    separate p e = true ∧ separate e p = true := by
  obtain ⟨i,d,rfl⟩ := a
  obtain ⟨c,m,g,rfl⟩ := h
  cases i <;> cases d <;> cases c <;> cases m <;> cases g <;> decide +kernel

theorem conflict {p e s r : Text} (k : separate p e = true)
    (h : s ≠ []) (f : s <:+ e) (a : s <+: r) (b : p <+: r) : False := by
  obtain ⟨xs,rfl⟩ := f
  have m := List.all_eq_true.mp k s (covers h xs)
  simp only [Bool.not_eq_true',Bool.or_eq_false_iff] at m
  rcases List.prefix_or_prefix_of_prefix b a with d|d
  · exact Bool.noConfusion (m.1.symm.trans (List.isPrefixOf_iff_prefix.mpr d))
  · exact Bool.noConfusion (m.2.symm.trans (List.isPrefixOf_iff_prefix.mpr d))

theorem place {s p e : Text} (left : Initial p) (right : Final e) (ne : s ≠ [])
    {x z : Text} (a : p <+: s ++ z) (b : e <:+ x ++ s) :
    ∃ y, s = p ++ y ++ e := by
  have d := split_check left right
  rcases List.suffix_or_suffix_of_suffix b (List.suffix_append x s) with g|g
  · obtain ⟨t,rfl⟩ := g
    obtain ⟨u,h⟩ : p <+: t ++ (e ++ z) := by simpa using a
    rcases List.append_eq_append_iff.mp h with ⟨y,l,_⟩|⟨y,l,m⟩
    · subst t
      exact ⟨y,rfl⟩
    · by_cases j : y = []
      · subst y
        simp at l
        exact ⟨[],by simp [l]⟩
      · exact (conflict d.2 j ⟨t,l.symm⟩ ⟨u,m.symm⟩ (List.prefix_append e z)).elim
  · exact (conflict d.1 ne g (List.prefix_append s z) a).elim

-- connects: Panini.Whole.LiquidRun | Panini.Whole.LiquidSplit | middle | Two independently possible cuts leave a grammatical sentence between them.
theorem middle {x y z : Text} (h : Licensed (x ++ y)) (k : Licensed (y ++ z))
    (ne : y ≠ []) : Licensed y := by
  obtain ⟨u,b,c,e,_,t,v⟩ := (frame _).mp h
  obtain ⟨_,p,j,l,a,_,f⟩ := (frame _).mp k
  obtain ⟨w,d⟩ := place a t ne (x := x) (z := z) ⟨j ++ l,by simpa using f.symm⟩ ⟨b ++ c,v.symm⟩
  rw [List.all_append,Bool.and_eq_true] at u
  exact (frame _).mpr ⟨u.2,p,w,e,a,t,d⟩

end Panini.Whole.StreamCut
