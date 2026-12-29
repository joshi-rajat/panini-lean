import Panini.Integration.Engine

/-!
# When do competing rules give the same observable result?

Work with a ranked system and an arbitrary observation of a completed
derivation. Observations can be full final states, spellings, or particular
features. A local test asks whether each pair of immediate choices has
*some* continuations with equal observations. With a decreasing rank this
is equivalent to requiring *all* complete runs from a common state to
agree. No bound on the number of states is required.
-/

namespace Panini.Confluence
open Integration.Engine

universe u v w
variable {S : Type u} {R : Type v} {A : Type w}

def Unique (G : System S R) (read : S → A) : Prop :=
  ∀ s x y, x ∈ outcomes G s → y ∈ outcomes G s → read x = read y

def Compatible (G : System S R) (read : S → A) : Prop :=
  ∀ s r t q u, (r,t) ∈ G.next s → (q,u) ∈ G.next s →
    ∃ x ∈ outcomes G t, ∃ y ∈ outcomes G u, read x = read y

theorem extend {G : System S R} {s t x : S} {r : R}
    (h : (r,t) ∈ G.next s) (hx : x ∈ outcomes G t) : x ∈ outcomes G s := by
  obtain ⟨tr,legal⟩ := mem_outcomes.mp hx
  exact mem_outcomes.mpr ⟨_,.step h legal⟩

theorem unique_of_compatible {G : System S R} {read : S → A} (h : Compatible G read)
    (s x y : S) (hx : x ∈ outcomes G s) (hy : y ∈ outcomes G s) : read x = read y := by
  rw [outcomes_eq] at hx hy
  split at hx
  · rename_i nil
    rw [if_pos nil] at hy
    rw [List.mem_singleton.mp hx, List.mem_singleton.mp hy]
  · rename_i nonempty
    rw [if_neg nonempty] at hy
    obtain ⟨⟨r,t⟩,ht,hxt⟩ := List.mem_flatMap.mp hx
    obtain ⟨⟨q,z⟩,hz,hyz⟩ := List.mem_flatMap.mp hy
    obtain ⟨a,ha,b,hb,ab⟩ := h s r t q z ht hz
    exact (unique_of_compatible h t x a hxt ha).trans
      (ab.trans (unique_of_compatible h z b y hb hyz))
termination_by G.rank s
decreasing_by
  · exact G.decreases _ _ _ ht
  · exact G.decreases _ _ _ hz

theorem criterion (G : System S R) (read : S → A) :
    Unique G read ↔ Compatible G read := by
  constructor
  · intro h s r t q z ht hz
    obtain ⟨_,x,hx⟩ := exists_legal G t
    obtain ⟨_,y,hy⟩ := exists_legal G z
    have a := mem_outcomes.mpr ⟨_,hx⟩
    have b := mem_outcomes.mpr ⟨_,hy⟩
    exact ⟨_,a,_,b,h s x y (extend ht a) (extend hz b)⟩
  · exact fun h => unique_of_compatible h

/-- A counterexample is a fork with disjoint sets of observations. -/
def BadAt (G : System S R) (read : S → A) (s : S) : Prop :=
  ∃ r t q z, (r,t) ∈ G.next s ∧ (q,z) ∈ G.next s ∧
    ∀ x ∈ outcomes G t, ∀ y ∈ outcomes G z, read x ≠ read y

theorem bad_iff (G : System S R) (read : S → A) :
    (∃ s, BadAt G read s) ↔ ¬ Unique G read := by
  rw [criterion]
  constructor
  · rintro ⟨s,r,t,q,z,ht,hz,none⟩ h
    obtain ⟨x,hx,y,hy,eq⟩ := h s r t q z ht hz
    exact none x hx y hy eq
  · intro h
    apply Classical.byContradiction
    intro no
    apply h
    intro s r t q z ht hz
    apply Classical.byContradiction
    intro apart
    exact no ⟨s,r,t,q,z,ht,hz,fun x hx y hy e => apart ⟨x,hx,y,hy,e⟩⟩

/-- An executable test of all pairs of next moves at a particular state. -/
def bad [DecidableEq A] (G : System S R) (read : S → A) (s : S) : Bool :=
  (G.next s).any fun a => (G.next s).any fun b =>
    (outcomes G a.2).all fun x => (outcomes G b.2).all fun y => decide (read x ≠ read y)

theorem bad_exact [DecidableEq A] (G : System S R) (read : S → A) (s : S) :
    bad G read s = true ↔ BadAt G read s := by
  simp only [bad,List.any_eq_true,List.all_eq_true,decide_eq_true_eq,BadAt]
  constructor
  · rintro ⟨⟨r,t⟩,ht,⟨q,z⟩,hz,d⟩
    exact ⟨r,t,q,z,ht,hz,d⟩
  · rintro ⟨r,t,q,z,ht,hz,d⟩
    exact ⟨(r,t),ht,(q,z),hz,d⟩

theorem finite_test [DecidableEq A] (G : System S R) (read : S → A)
    (states : List S) (full : ∀ s, s ∈ states) :
    states.any (bad G read) = false ↔ Unique G read := by
  rw [← Bool.not_eq_true, List.any_eq_true]
  simp only [bad_exact, full, true_and, bad_iff, Classical.not_not]

end Panini.Confluence
