import Panini.Whole.SightSentence

/-!
# Exactly when can the roles be reversed?

Do not change the sentence, the lexical analyses, the event, the
referents or their counts. Only change which participant performs
the action. Agreement tests number categories, not exact cardinalities.
-/

namespace Panini.Whole.Sight
open Batch Grammar Certified
open B063 (Count)

def analyses (x : Scene) (w : Sentence) :=
  [Side.first,.second].filter fun a => (run x a).contains w

theorem reads (x : Scene) (w : Sentence) (a : Side) :
    a ∈ analyses x w ↔ Means x a w := by
  have u : a ∈ [Side.first,.second] := by cases a <;> decide
  simp [analyses,u,exact]

def Both (p : Participant) (w : String) :=
  Names p .nom w ∧ Names p .acc w

def Shared (x : Scene) (w : String) :=
  ∃ n, Nominal.Numbered x.first.count n ∧ Nominal.Numbered x.second.count n ∧
    w = finite x.action n

theorem reversal (x : Scene) (w : Sentence) :
    analyses x w = [.first,.second] ↔
      x.first.id ≠ x.second.id ∧ Tense.Present x.time ∧ Shared x w.2.2 ∧
      Both x.first w.1 ∧ Both x.second w.2.1 := by
  have d : analyses x w = [.first,.second] ↔
      Means x .first w ∧ Means x .second w := by
    rw [← reads,← reads]
    unfold analyses
    cases f : (run x .first).contains w <;> cases g : (run x .second).contains w <;>
      simp [f,g]
  rw [d]
  constructor
  · rintro ⟨⟨e,⟨t,n,j,y⟩,a,b⟩,_,⟨_,m,k,z⟩,c,d⟩
    obtain rfl := ((identifies ..).mp (y.symm.trans z)).2
    exact ⟨e,t,⟨n,j,k,y⟩,⟨a,c⟩,d,b⟩
  · rintro ⟨e,t,⟨n,j,k,y⟩,⟨a,c⟩,d,b⟩
    exact ⟨⟨e,⟨t,n,j,y⟩,a,b⟩,e,⟨t,n,k,y⟩,c,d⟩

def SameNumber (p q : Participant) :=
  ∃ n, Nominal.Numbered p.count n ∧ Nominal.Numbered q.count n

theorem verb_decides (x : Scene) (w : Sentence) (a : Side)
    (h : w ∈ run x a) (d : ¬ SameNumber x.first x.second) :
    analyses x w = [a] := by
  have k : analyses x w ≠ [.first,.second] := by
    intro g
    obtain ⟨n,p,q,_⟩ := ((reversal ..).mp g).2.2.1
    exact d ⟨n,p,q⟩
  have m := (reads x w a).mpr ((exact ..).mp h)
  unfold analyses at *
  cases a <;> cases f : (run x .first).contains w <;>
    cases g : (run x .second).contains w <;> simp_all

theorem numbers (p q : Participant) :
    SameNumber p q ↔
      p.count = 1 ∧ q.count = 1 ∨ p.count = 2 ∧ q.count = 2 ∨
      3 ≤ p.count ∧ 3 ≤ q.count := by
  constructor
  · rintro ⟨n,t⟩
    cases n with
    | sg => exact .inl t
    | du => exact .inr (.inl t)
    | pl => exact .inr (.inr t)
  · rintro (t|t|t)
    · exact ⟨.sg,t⟩
    · exact ⟨.du,t⟩
    · exact ⟨.pl,t⟩

end Panini.Whole.Sight
