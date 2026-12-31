import Panini.Whole.EndingVeto
import Panini.Grammar.Scheduler

/-!
# Choose among ordinary sources at a single compound boundary

Vetoes and restoration operate on each highest-ranked source. The
function assigning ranks is a parameter. Tied proposals all survive.
Inputs without a proposal are outside this fragment.
-/

namespace Panini.Whole.Samasanta
open Certified CompoundsFinal CompoundSuffixes Grammar.Scheduler

abbrev Ranking := Ground → Nat
abbrev History := Ground × Path

def cite (π : Ranking) (g : Ground) : Candidate Ground :=
  ⟨⟨5,4,number g⟩,by cases g <;> decide,π g,g,none⟩

def pool (π : Ranking) (i : Input) :=
  (grounds.filter (active i)).map (cite π)

def search (π : Ranking) (i : Input) :=
  resolve .strength (pool π i)

def Winner (π : Ranking) (i : Input) (g : Ground) :=
  Applicable i g ∧ ∀ d, Applicable i d → π d ≤ π g

theorem listed (π : Ranking) (i : Input) (c : Candidate Ground) :
    c ∈ pool π i ↔ ∃ g, Applicable i g ∧ cite π g = c := by
  simp [pool,exhaustive,exists_iff]

theorem winners (π : Ranking) (i : Input) (g : Ground) :
    g ∈ search π i ↔ Winner π i g := by
  rw [search,outcome_iff]
  constructor
  · rintro ⟨c,u,h,k⟩
    obtain ⟨d,a,rfl⟩ := (listed ..).mp u
    have e : g = d := k.resolve_right (by simp [cite])
    subst d
    exact ⟨a,fun b p => h _ ((listed ..).mpr ⟨b,p,rfl⟩)⟩
  · rintro ⟨v,h⟩
    refine ⟨_,(listed ..).mpr ⟨g,v,rfl⟩,?_,.inl rfl⟩
    intro c u
    obtain ⟨d,a,rfl⟩ := (listed ..).mp u
    exact h d a

def Valid (i : Input) := Tat i.f ∧ ∃ g, Applicable i g

theorem winner_exists (π : Ranking) (i : Input) (h : Valid i) :
    ∃ g, Winner π i g := by
  obtain ⟨g,u⟩ := h.2
  have e : cite π g ∈ pool π i := (listed ..).mpr ⟨g,u,rfl⟩
  obtain ⟨d,k⟩ := List.exists_mem_of_ne_nil _
    ((nonempty_iff .strength (pool π i)).mpr (List.ne_nil_of_mem e))
  exact ⟨d,(winners ..).mp k⟩

def generate (π : Ranking) (i : Input) : List (History × Result) :=
  if tat i.f then (search π i).flatMap fun g =>
    (expand i g).map fun x => ((g,x.1),x.2)
  else []

def Derives (π : Ranking) (i : Input) (h : History) (r : Result) :=
  Tat i.f ∧ Winner π i h.1 ∧ Grants i (initial i h.1 h.2) h.1 ∧
    Licensed i h.1 h.2 ∧ Footprint i h.1 h.2 r

theorem checked (π : Ranking) (i : Input) (h : History) (r : Result) :
    (h,r) ∈ generate π i ↔ Derives π i h r := by
  obtain ⟨g,p⟩ := h
  have t : tat i.f = true ↔ Tat i.f := by simp [tat,Tat]
  unfold generate
  by_cases e : Tat i.f
  · rw [if_pos (t.mpr e),List.mem_flatMap]
    constructor
    · rintro ⟨x,h,k⟩
      obtain ⟨⟨u,v⟩,a,b⟩ := List.mem_map.mp k
      simp only [Prod.mk.injEq] at b
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := b
      have w := (winners ..).mp h
      obtain ⟨y,z⟩ := (spelling ..).mp a
      exact ⟨e,w,genuine _ _ _ w.1 y,y,z⟩
    · rintro ⟨_,v,_,y,z⟩
      exact ⟨g,(winners ..).mpr v,List.mem_map.mpr
        ⟨(p,r),(spelling ..).mpr ⟨y,z⟩,rfl⟩⟩
  · simp [mt t.mp e,Derives,e]

theorem extends_winner (π : Ranking) (i : Input) (g : Ground)
    (t : Tat i.f) (w : Winner π i g) : ∃ p r, Derives π i (g,p) r := by
  have v : ∃ p, Licensed i g p := by
    by_cases a : Blocked i
    · exact ⟨.suppress,a⟩
    · exact ⟨.append,a⟩
  obtain ⟨p,u⟩ := v
  exact ⟨p,_,t,w,genuine _ _ _ w.1 u,u,(formation ..).mp rfl⟩

def endings (π : Ranking) : Pass Input History Result where
  accepts := Valid
  allows := Derives π
  run := generate π
  checked := checked π
  progress i := by
    constructor
    · intro v
      obtain ⟨g,w⟩ := winner_exists π i v
      obtain ⟨p,r,u⟩ := extends_winner _ _ _ v.1 w
      exact ⟨(g,p),r,u⟩
    · rintro ⟨h,r,t,w,_⟩
      exact ⟨t,h.1,w.1⟩

end Panini.Whole.Samasanta
