import Panini.Whole.EndingOrder

/-!
# When does source order matter?

Vary the ranking over all sources, including ties. Observe the
compound with its internal suffix, forgetting the reason for it.
A single source can always be isolated by a suitable ranking.
-/

namespace Panini.Whole.Samasanta
open Certified CompoundsFinal

def Leaves (i : Input) (g : Ground) := Blocked i ∨ optional g = true
def Adds (i : Input) (g : Ground) := ¬ Blocked i ∨ Exception i g

def Produces (i : Input) (g : Ground) (r : Result) :=
  (Leaves i g ∧ r = bare i.f) ∨ (Adds i g ∧ r = attach i.f (affix g))

theorem observable (π : Ranking) (i : Input) (r : Result) :
    r ∈ (endings π).outputs i ↔ Tat i.f ∧ ∃ g, Winner π i g ∧ Produces i g r := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨g,p⟩,t,w,_,a,b⟩
    refine ⟨t,g,w,?_⟩
    have e := (formation ..).mpr b
    cases p
    · exact .inr ⟨.inl a,e⟩
    · exact .inl ⟨.inr a,e⟩
    · exact .inl ⟨.inl a,e⟩
    · exact .inr ⟨.inr a,e⟩
  · rintro ⟨t,g,w,d⟩
    have step (p : Path) (u : Licensed i g p) (v : r = result i g p) :
        (endings π).allows i (g,p) r :=
      ⟨t,w,genuine _ _ _ w.1 u,u,(formation ..).mp v⟩
    rcases d with ⟨a|a,e⟩ | ⟨a|a,e⟩
    · exact ⟨_,step .suppress a e⟩
    · exact ⟨_,step .skip a e⟩
    · exact ⟨_,step .append a e⟩
    · exact ⟨_,step .reinstate a e⟩

def prefer (g : Ground) : Ranking := fun d => if d = g then 1 else 0

theorem isolate (i : Input) (g : Ground) (t : Tat i.f) (a : Applicable i g)
    (r : Result) :
    r ∈ (endings (prefer g)).outputs i ↔ Produces i g r := by
  rw [observable,and_iff_right t]
  constructor
  · rintro ⟨d,w,v⟩
    have e := w.2 _ a
    by_cases h : d = g
    · exact h ▸ v
    · simp [prefer,h] at e
  · intro h
    exact ⟨g,⟨a,by intro d _; unfold prefer; split <;> simp⟩,h⟩

def Invariant (i : Input) :=
  ∀ (π ρ : Ranking) r, r ∈ (endings π).outputs i ↔ r ∈ (endings ρ).outputs i

theorem criterion (i : Input) (t : Tat i.f) :
    Invariant i ↔ ∀ g d, Applicable i g → Applicable i d →
      ∀ r, Produces i g r ↔ Produces i d r := by
  constructor
  · intro h g d a b r
    rw [← isolate _ _ t a,← isolate _ _ t b,h]
  · intro h π ρ r
    have incl (x y : Ranking) (v : r ∈ (endings x).outputs i) :
        r ∈ (endings y).outputs i := by
      obtain ⟨_,g,w,k⟩ := (observable ..).mp v
      obtain ⟨d,u⟩ := winner_exists y i ⟨t,g,w.1⟩
      exact (observable ..).mpr ⟨t,d,u,(h g d w.1 u.1 _).mp k⟩
    exact ⟨incl π ρ,incl ρ π⟩

theorem suffix_inj (f : Frame) (m n : Suffix) :
    attach f m = attach f n ↔ m = n := by
  simp [attach,Result.ext_iff]

def Same (i : Input) (g d : Ground) :=
  (Leaves i g ↔ Leaves i d) ∧ (Adds i g ↔ Adds i d) ∧ (Adds i g → affix g = affix d)

theorem agreement (i : Input) (g d : Ground) :
    (∀ r, Produces i g r ↔ Produces i d r) ↔ Same i g d := by
  constructor
  · intro v
    have a := v (bare i.f)
    have b := v (attach i.f (affix g))
    have c := v (attach i.f (affix d))
    have ne (s : Suffix) := Ne.symm (separate i.f s)
    simp only [Produces,separate,ne,and_false,or_false,false_or,
      suffix_inj,eq_self_iff_true,and_true] at a b c
    exact ⟨a,⟨fun h => ((b.mp h).1),fun h => ((c.mpr h).1)⟩,fun h => (b.mp h).2⟩
  · rintro ⟨a,b,c⟩ r
    rw [Produces,Produces,a,← b]
    exact or_congr_right (and_congr_right fun h => by rw [c h])

theorem independent (i : Input) (t : Tat i.f) :
    Invariant i ↔ ∀ g d, Applicable i g → Applicable i d → Same i g d := by
  simp only [criterion i t,agreement]

end Panini.Whole.Samasanta
