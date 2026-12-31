import Panini.Whole.VerseSlide

/-!
# Recoverability from continuous spelling

The letter counts below are only a necessary test. The last step
uses equality of the ordered strings, including the whole gap.
-/

namespace Panini.Whole.Verse
open Batch Certified Repetition

def flat (xs : List String) := (xs.map String.data).flatten

theorem flat_append (xs ys : List String) :
    flat (xs ++ ys) = flat xs ++ flat ys := by
  simp [flat]

theorem continuous (xs : List String) : (String.join xs).data = flat xs := by
  have h (s : String) (l : List String) :
      (l.foldl (· ++ ·) s).data = s.data ++ flat l := by
    induction l generalizing s with
    | nil => simp [flat]
    | cons x xs ih =>
      rw [List.foldl_cons,ih]
      simp [flat,String.data_append]
  simpa [String.join] using h "" xs

def exactCopy (p : Particle) (b : Bool) :=
  b = false ∨ p = .pra ∨ p = .ud

def double (p : Particle) (b : Bool) := flat (twice p b)

theorem pure (p : Particle) (b : Bool) (h : exactCopy p b) :
    double p b = code p ++ code p := by
  rcases h with rfl|rfl|rfl
  · simp [double,twice,flat,code]
  · cases b <;> rfl
  · cases b <;> rfl

def weight (xs : Code) :=
  xs.count 'a' + 2 * xs.count 'p' + 4 * xs.count 'r' + 8 * xs.count 'm' +
    16 * xs.count 'd' + 32 * xs.count 'M'

theorem additive (xs ys : Code) : weight (xs ++ ys) = weight xs + weight ys := by
  simp only [weight,List.count_append]
  omega

theorem distinguish (x y : Particle) (b c : Bool)
    (e : weight (double x b) + weight (code y) =
      weight (code x) + weight (double y c)) :
    x = y ∧ (exactCopy x b ↔ exactCopy y c) := by
  cases x <;> cases y <;> cases b <;> cases c <;>
    first | (exfalso; revert e; decide) | exact ⟨rfl,by simp [exactCopy]⟩

theorem necessary (x : Particle) (b : Bool) (g r : Code)
    (e : double x b ++ g = code x ++ r) : exactCopy x b := by
  have h := congrArg (fun xs => xs[2]?) e
  have k : 2 < (double x b).length := by cases x <;> cases b <;> decide
  dsimp only at h
  rw [List.getElem?_append_left k] at h
  by_cases t : exactCopy x b
  · exact t
  cases x <;> cases b <;> simp [exactCopy] at t
  all_goals
    rw [List.getElem?_append_left (by decide)] at h
    contradiction

theorem flattening (x y : Particle) (b c : Bool) (g : Code) :
    double x b ++ g ++ code y = code x ++ g ++ double y c ↔
    x = y ∧ exactCopy x b ∧ exactCopy y c ∧ ∃ n, g = copies x n := by
  constructor
  · intro e
    have v := congrArg weight e
    simp only [additive] at v
    obtain ⟨rfl,h⟩ := distinguish x y b c (by omega)
    have a := necessary x b _ _ (by simpa only [List.append_assoc] using e :
      double x b ++ (g ++ code x) = code x ++ (g ++ double x c))
    rw [pure _ _ a,pure _ _ (h.mp a)] at e
    refine ⟨rfl,a,h.mp a,(slides ..).mp ?_⟩
    exact List.append_cancel_left (List.append_cancel_right
      (by simpa [List.append_assoc] using e :
        (code x ++ (code x ++ g)) ++ code x = (code x ++ (g ++ code x)) ++ code x))
  · rintro ⟨rfl,u,v,h⟩
    have e := (slides _ _).mpr h
    rw [pure _ _ u,pure _ _ v]
    simpa only [List.append_assoc] using
      congrArg (fun l => code x ++ l ++ code x) e


def Run (s t : Site) (g : List String) :=
  s.particle = t.particle ∧ exactCopy s.particle s.connected ∧
  exactCopy t.particle t.connected ∧ ∃ n, flat g = copies s.particle n

theorem spelling (l r : List String) (s t : Site) (g : List String) :
    String.join (l ++ expanded s ++ g ++ original t ++ r) =
    String.join (l ++ original s ++ g ++ expanded t ++ r) ↔ Run s t g := by
  rw [String.ext_iff,continuous,continuous]
  simp only [flat_append]
  rw [List.append_left_inj]
  simp only [List.append_assoc,List.append_right_inj]
  have k (z : Site) : flat (original z) = code z.particle := by
    simp [flat,original,code]
  rw [k,k]
  simpa only [List.append_assoc] using
    flattening s.particle t.particle s.connected t.connected (flat g)

theorem ambiguity {q : Verse} {i j : Path} {o w : List String}
    (x : (i,o) ∈ search.run q) (y : (j,w) ∈ search.run q) (e : i.1 < j.1) :
    ∃ a s g t d, q.tokens = a ++ .particle s :: (g ++ .particle t :: d) ∧
      i.1 = a.length ∧ j.1 = a.length + 1 + g.length ∧
      (o = w ↔ SameRun s t (words g)) ∧
      (String.join o = String.join w ↔ Run s t (words g)) := by
  obtain ⟨a,s,b,l,f,u⟩ := (search.checked ..).mp x
  obtain ⟨c,t,d,r,k,v⟩ := (search.checked ..).mp y
  obtain ⟨g,rfl,rfl⟩ := ordered a b c d s t (l.symm.trans r) (by omega)
  refine ⟨a,s,g,t,d,l,f,by rw [k]; simp; omega,?_⟩
  rw [((reading ..).mp u).2.2,((reading ..).mp v).2.2]
  simpa only [output,lineAt,words,List.map_append,List.map_cons,original,
    List.append_assoc,List.cons_append,List.nil_append,text] using
    And.intro (locations (words a) (words d) s t (words g))
      (spelling (words a) (words d) s t (words g))

end Panini.Whole.Verse
