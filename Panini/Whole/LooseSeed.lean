import Panini.Whole.LooseFast

/-!
# Find an expandable grouping without enumerating the plans

A proposed ṇamul pair can absorb any extra episodes. When all
pieces are ordinary gerunds, combine adjacent matching actions
greedily. This gives a double whenever one is possible.
-/

namespace Panini.Whole.Loose
open Bhuj
open Group (Part flatten)

def greedy : List Act → List Part
  | [] => []
  | [a] => [⟨a,0⟩]
  | a :: b :: l =>
    if a = b then ⟨a,1⟩ :: greedy l else ⟨a,0⟩ :: greedy (b :: l)

theorem greedy_ok (as : List Act) :
    (greedy as ∈ Group.split as) ∧ (Once (greedy as) ↔ Group.Alternating as) := by
  induction as using Group.split.induct with
  | case1 => simp [greedy,Group.split,Once,Group.Alternating]
  | case2 a => simp [greedy,Group.split,Once,Group.Alternating]
  | case3 a b l ih jh =>
    rw [greedy,Group.split,Group.Alternating]
    split
    · rename_i h
      subst b
      exact ⟨List.mem_append_right _ (List.mem_map.mpr ⟨_,jh.1,rfl⟩),by simp [single]⟩
    · rename_i h
      exact ⟨List.mem_append_left _ (List.mem_map.mpr ⟨_,ih.1,rfl⟩),
        by rw [single,ih.2]; simp [h]⟩

def plain (ps : List Part) := ps.all (fun p => p.extra == 0)

theorem plain_iff (ps : List Part) : plain ps = true ↔ Once ps := by
  simp [plain,Once,List.all_eq_true]

def seed (w : String) :=
  if plain (candidate w) then greedy (roots w) else candidate w

theorem small (l : List Hint) : Group.Short (suggest l) := by
  induction l using suggest.induct <;> simp_all [Group.Short,suggest]

theorem seed_ok (w : String) (h : Productive w) :
    Group.Short (seed w) ∧ (∃ cs, Letters w (seed w) cs) ∧
    (Once (seed w) → Group.Alternating (roots w)) := by
  have q := (quick_iff _).mpr h
  obtain ⟨cs,a⟩ := Option.isSome_iff_exists.mp q
  have k : Letters w (candidate w) cs := (timed_iff ..).mp a
  unfold seed
  split
  · rename_i f
    have m := greedy_ok (roots w)
    exact ⟨((Group.lists ..).mp m.1).2,restore (transparent k ((plain_iff _).mp f)) m.1,m.2.mp⟩
  · rename_i f
    exact ⟨small _,⟨_,k⟩,fun v => (f ((plain_iff _).mpr v)).elim⟩

end Panini.Whole.Loose
