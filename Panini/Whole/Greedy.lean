import Panini.Whole.Meanings

/-!
# Reconstruct a tree from one complete interpretation

When reading the next token, collapse the preceding constituents
that the supplied interpretation attaches to its head. We prove
that on an actual tree, this procedure cannot merge too early.
An arbitrary interpretation can be inconsistent. Its candidate will
still have to pass the scope and case checks at every node.
-/

namespace Panini.Whole.Nested
open Certified.CompoundScope

abbrev Probe := Nat → Nat → Bool

def Hits (p : Probe) : Parents := fun d h => p d h = true

def probe (r : List Fact) : Probe := fun d h =>
  r.any fun f => f.predicateId == 1 && f.occurrence == d && f.role == h

theorem probe_iff {r : List Fact} {t : Tree} (m : States r t) (d h : Nat) :
    Hits (probe r) d h ↔ (d,h) ∈ t.arcs := by
  rw [Hits,probe,List.any_eq_true,projected]
  constructor
  · rintro ⟨⟨x,a,b,f⟩,k,v⟩
    simp only [Bool.and_eq_true,beq_iff_eq] at v
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := v
    exact ⟨f,(m _).mp k⟩
  · rintro ⟨f,k⟩
    exact ⟨_,(m _).mpr k,by simp⟩

def collapse (p : Probe) (t : Tree) : Forest → Forest
  | [] => [t]
  | a :: st =>
    if p a.head.id t.head.id then collapse p (.node a t) st
    else t :: a :: st

def feed (p : Probe) (st : Forest) (xs : List Token) :=
  xs.foldl (fun prior v => collapse p (.leaf v) prior) st

def Clear (p : Probe) (st : Forest) (vs : List Token) :=
  ∀ a rest, st = a :: rest → ∀ v ∈ vs, ¬Hits p a.head.id v.id

theorem retain {p : Probe} {t : Tree} {st : Forest} (h : Clear p st t.tokens) :
    collapse p t st = t :: st := by
  cases st with
  | nil => rfl
  | cons a st =>
    rw [collapse,if_neg (show p a.head.id t.head.id ≠ true from h a st rfl t.head (last_mem t))]

theorem process {p : Probe} (f : Functional (Hits p)) (t : Tree)
    (d : Distinct t) (k : Covered (Hits p) t) (st : Forest) (h : Clear p st t.front) :
    feed p st t.tokens = collapse p t st := by
  induction t generalizing st with
  | leaf v => rfl
  | node a b l r =>
    rw [Tree.front] at h
    have c : Clear p st a.tokens :=
      fun t rest e v m => h t rest e v (List.mem_append_left _ m)
    have q : Clear p st a.front := by
      rw [last] at c
      exact fun t rest e v m => c t rest e v (List.mem_append_left _ m)
    have bnd := apart d
    have other : Clear p (a :: st) b.front := by
      rintro t rest eq v m j
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      have unique := f _ _ _ j k.2.2
      have nd := bnd.2.1
      rw [Distinct,last,List.map_append] at nd
      exact (List.pairwise_append.mp nd).2.2 _ (List.mem_map_of_mem m) _ (by simp) unique
    have e : feed p st (Tree.node a b).tokens = feed p (feed p st a.tokens) b.tokens := by
      simp [feed,Tree.tokens,List.foldl_append]
    rw [e,l bnd.1 k.1 st q,retain c,r bnd.2.1 k.2.1 _ other,collapse,if_pos (show p a.head.id b.head.id = true from k.2.2)]

theorem reconstruct {r : List Fact} {t : Tree} (d : Distinct t) (m : States r t) :
    feed (probe r) [] t.tokens = [t] := by
  have f : Functional (Hits (probe r)) :=
    fun i x y a b => single_parent d i x y ((probe_iff m ..).mp a) ((probe_iff m ..).mp b)
  have k : Covered (Hits (probe r)) t :=
    (covers_iff ..).mpr (fun _ h => (probe_iff m ..).mpr h)
  exact process f t d k [] (by simp [Clear])

end Panini.Whole.Nested
