import Panini.Whole.Grouping

/-!
# Can two bracketings share the same governors?

For a single compound each nonfinal word is the head of a left
subtree once. It has a governor inside that compound. Compare the
top splits of two parses of the same token sequence. If one left
span is shorter, its final word has its parent outside the other
left span in one parse and inside it in the other.
-/

namespace Panini.Whole.Nested

def Tree.front : Tree → List Token
  | .leaf _ => []
  | .node a b => a.tokens ++ b.front

theorem last (t : Tree) : t.tokens = t.front ++ [t.head] := by
  induction t with
  | leaf _ => rfl
  | node a b _ ih => simp only [Tree.tokens,Tree.front,Tree.head,ih,List.append_assoc]

theorem last_mem (t : Tree) : t.head ∈ t.tokens := by rw [last]; simp

theorem positive (t : Tree) : 0 < t.tokens.length := by rw [last]; simp

theorem unshared (a b : Tree) :
    (Tree.node a b).tokens ≠ [v] := by
  intro h
  have e := congrArg List.length h
  simp only [Tree.tokens,List.length_append,List.length_cons,List.length_nil] at e
  have p := positive a
  have q := positive b
  omega

abbrev Parents := Nat → Nat → Prop

def Functional (p : Parents) := ∀ d x y, p d x → p d y → x = y

def Covered (p : Parents) : Tree → Prop
  | .leaf _ => True
  | .node a b => Covered p a ∧ Covered p b ∧ p a.head.id b.head.id

theorem covered {u : Context} {t : Tree} (k : Licensed u t) :
    Covered (Residual.Connects u.links) t := by
  induction k with
  | leaf _ => trivial
  | node _ _ m a b => exact ⟨a,b,m.2.2.2.1⟩

theorem parent {p : Parents} {t : Tree} (k : Covered p t) {v : Token}
    (h : v ∈ t.front) : ∃ w ∈ t.tokens, p v.id w.id := by
  induction t with
  | leaf _ => contradiction
  | node a b l r =>
    rw [Tree.front] at h
    rw [Covered] at k
    rcases List.mem_append.mp h with e|e
    · rw [last] at e
      rcases List.mem_append.mp e with j|j
      · obtain ⟨w,m,f⟩ := l k.1 j
        exact ⟨w,List.mem_append_left _ m,f⟩
      · obtain rfl := List.mem_singleton.mp j
        exact ⟨b.head,List.mem_append_right _ (last_mem b),k.2.2⟩
    · obtain ⟨w,m,f⟩ := r k.2.1 e
      exact ⟨w,List.mem_append_right _ m,f⟩

def Distinct (t : Tree) := (t.tokens.map Token.id).Nodup

theorem apart {a b : Tree} (k : Distinct (.node a b)) :
    Distinct a ∧ Distinct b ∧
      ∀ x ∈ a.tokens, ∀ y ∈ b.tokens, x.id ≠ y.id := by
  simp only [Distinct,Tree.tokens,List.map_append,List.Nodup,List.pairwise_append] at *
  exact ⟨k.1,k.2.1,fun _ x _ y =>
    k.2.2 _ (List.mem_map_of_mem x) _ (List.mem_map_of_mem y)⟩

theorem compare_splits {p : Parents} (f : Functional p) {a b c d : Tree}
    (k : Distinct (.node c d)) (l : Covered p (.node a b)) (r : Covered p (.node c d))
    (e : a.tokens ++ b.tokens = c.tokens ++ d.tokens) : c.tokens.length ≤ a.tokens.length := by
  apply Nat.le_of_not_lt
  intro h
  have sub : a.tokens <+: c.front :=
    List.prefix_of_prefix_length_le (List.prefix_append _ b.tokens)
      (by rw [e,last c,List.append_assoc]; exact List.prefix_append ..)
      (by rw [last c,List.length_append,List.length_singleton] at h; omega)
  have m := parent r.1 (sub.subset (last_mem a))
  obtain ⟨w,z,q⟩ := m
  have g : b.head = d.head := by
    have v := congrArg List.getLast? e
    rw [last b,last d] at v
    simpa [List.getLast?_append] using v
  exact (apart k).2.2 w z _ (last_mem d) (g ▸ f _ _ _ q l.2.2)


theorem determined {p : Parents} (f : Functional p) {s t : Tree}
    (d : Distinct s) (k : Covered p s) (m : Covered p t) (e : s.tokens = t.tokens) : s = t := by
  induction s generalizing t with
  | leaf v =>
    cases t with
    | leaf w => exact congrArg Tree.leaf (List.cons.inj e).1
    | node c b => exact (unshared c b e.symm).elim
  | node a b l r =>
    cases t with
    | leaf v => exact (unshared a b e).elim
    | node c g =>
      have u : Distinct (.node c g) := by unfold Distinct; rw [← e]; exact d
      have le := compare_splits f u k m e
      have ge := compare_splits f d m k e.symm
      obtain ⟨x,y⟩ := List.append_inj e (Nat.le_antisymm ge le)
      obtain rfl := l (apart d).1 k.1 m.1 x
      obtain rfl := r (apart d).2.1 k.2.1 m.2.1 y
      rfl

-- connects: Panini.Whole.Grouping | Panini.Whole.Residual | one_root | Assigning each token at most one eligible residual governor forces uniqueness of any complete single compound.
theorem one_root {u : Context} (unique : Functional (Residual.Connects u.links))
    {xs : List Token} {s t : Tree}
    (p : verify u xs [s] = true) (q : verify u xs [t] = true) : s = t := by
  obtain ⟨d,e,k⟩ := (verifies ..).mp p
  obtain ⟨_,j,m⟩ := (verifies ..).mp q
  simp [flatten] at e j
  exact determined unique (by unfold Distinct; rw [e]; exact d.2.1)
    (covered (k s (by simp))) (covered (m t (by simp))) (e.trans j.symm)

end Panini.Whole.Nested
