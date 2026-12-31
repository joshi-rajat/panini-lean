import Panini.Whole.Parents

/-!
# The dependency facts determine a single compound

Project a tree to the pairs of word occurrences joined at its nodes,
in the order of their dependents. On distinct tokens the graph is
functional. The fact check of 2.1.1 can therefore rule out structural
ambiguity even when several different governors were available.
-/

namespace Panini.Whole.Nested
open Certified.CompoundScope

def Tree.arcs : Tree → List (Nat × Nat)
  | .leaf _ => []
  | .node a b => a.arcs ++ (a.head.id,b.head.id) :: b.arcs

theorem dependents (t : Tree) : t.arcs.map Prod.fst = t.front.map Token.id := by
  induction t with
  | leaf _ => rfl
  | node a b l r =>
    rw [Tree.arcs,Tree.front,last a]
    simp [l,r]

theorem arc_count (t : Tree) : t.arcs.length + 1 = t.tokens.length := by
  have h := congrArg List.length (dependents t)
  rw [last]
  simp_all

theorem no_repeats {t : Tree} (k : Distinct t) : (t.arcs.map Prod.fst).Nodup := by
  rw [dependents]
  rw [Distinct,last,List.map_append] at k
  exact (List.pairwise_append.mp k).1

theorem projected (t : Tree) (d p : Nat) :
    (d,p) ∈ t.arcs ↔ ∃ r, (⟨1,d,p,r⟩ : Fact) ∈ t.facts := by
  induction t with
  | leaf x => simp [Tree.arcs,Tree.facts,lexical]
  | node a b l r =>
    simp [Tree.arcs,Tree.facts,connection,l,r,exists_or,or_assoc,or_left_comm,or_comm]

def arrows (t : Tree) : Parents := fun d p => (d,p) ∈ t.arcs

theorem single_parent {t : Tree} (k : Distinct t) : Functional (arrows t) := by
  have h := no_repeats k
  unfold Functional arrows
  generalize t.arcs = ps at *
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp h
    intro d a b qa qb
    rcases List.mem_cons.mp qa with rfl | x <;> rcases List.mem_cons.mp qb with e | y
    · exact (Prod.mk.inj e).2.symm
    · exact (u (List.mem_map.mpr ⟨_,y,rfl⟩)).elim
    · subst p
      exact (u (List.mem_map.mpr ⟨_,x,rfl⟩)).elim
    · exact ih v _ _ _ x y

theorem covers_iff (p : Parents) (t : Tree) :
    Covered p t ↔ ∀ e ∈ t.arcs, p e.1 e.2 := by
  induction t with
  | leaf x => simp [Covered,Tree.arcs]
  | node a b l r =>
    simp only [Covered,Tree.arcs,l,r,List.forall_mem_append,List.forall_mem_cons]
    exact and_congr_right fun _ => and_comm

theorem recover_tree {s t : Tree} (d : Distinct s) (e : s.tokens = t.tokens)
    (m : ∀ f ∈ t.facts, f ∈ s.facts) : s = t := by
  refine determined (single_parent d) d ((covers_iff (arrows s) s).mpr (fun _ a => a))
    ((covers_iff _ _).mpr ?_) e
  rintro ⟨i,j⟩ h
  obtain ⟨r,f⟩ := (projected t i j).mp h
  exact (projected s i j).mpr ⟨r,m _ f⟩

theorem incomparable {s t : Tree} (d : Distinct s) (e : s.tokens = t.tokens) (h : s ≠ t) :
    (∃ f ∈ t.facts, f ∉ s.facts) ∧ (∃ f ∈ s.facts, f ∉ t.facts) := by
  have a : Distinct t := by unfold Distinct; rw [← e]; exact d
  constructor
  · apply Classical.byContradiction
    intro m
    exact h (recover_tree d e (fun f k => Classical.byContradiction (fun z => m ⟨f,k,z⟩)))
  · apply Classical.byContradiction
    intro m
    exact h (recover_tree a e.symm
      (fun f k => Classical.byContradiction (fun z => m ⟨f,k,z⟩))).symm

end Panini.Whole.Nested
