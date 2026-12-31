import Panini.Whole.VersePositions

/-!
# When two distinct positions give the same list of scan units

Compare the unit strings. Pre-sandhi copies occupy two units,
a joined pair one. This observation forgets tones and lexical
annotations but keeps those boundaries.
-/

namespace Panini.Whole.Verse
open Batch Certified Repetition

theorem same_key (x y : Particle) : key x = key y ↔ x = y := by
  cases x <;> cases y <;> decide

theorem changed (x : Particle) : joined x ≠ key x := by
  cases x <;> decide

theorem slide (a b : String) (l : List String) :
    a :: l = l ++ [b] ↔ a = b ∧ ∀ w ∈ l, w = a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append,List.cons.injEq,List.forall_mem_cons]
    by_cases e : a = x
    · subst x
      simp [ih]
    · simp [e,Ne.symm e]

def SameRun (s t : Site) (g : List String) :=
  s.connected = false ∧ t.connected = false ∧ s.particle = t.particle ∧
  ∀ w ∈ g, w = key s.particle

theorem collision (s t : Site) (g : List String) :
    expanded s ++ g ++ original t = original s ++ g ++ expanded t ↔ SameRun s t g := by
  obtain ⟨x,p,c⟩ := s
  obtain ⟨y,q,d⟩ := t
  cases c <;> cases d
  · simp only [SameRun,expanded,twice,original,Bool.false_eq_true,if_false,
      List.cons_append,List.nil_append,List.cons.injEq,true_and]
    rw [show g ++ [key y,key y] = (g ++ [key y]) ++ [key y] by simp,
      ← List.cons_append,List.append_left_inj,slide,same_key]
  · constructor
    · intro e
      have k := congrArg List.length e
      simp [expanded,original,twice] at k
    · simp [SameRun]
  · simp [expanded,original,twice,SameRun,changed]
  · simp [expanded,original,twice,SameRun,changed]

theorem locations (l r : List String) (s t : Site) (g : List String) :
    l ++ expanded s ++ g ++ original t ++ r =
    l ++ original s ++ g ++ expanded t ++ r ↔ SameRun s t g := by
  rw [List.append_left_inj]
  simp only [List.append_assoc,List.append_right_inj]
  simpa only [List.append_assoc] using collision s t g


theorem ordered (a b c d : List Token) (s t : Site)
    (e : a ++ .particle s :: b = c ++ .particle t :: d)
    (p : a.length < c.length) :
    ∃ g, c = a ++ .particle s :: g ∧ b = g ++ .particle t :: d := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => simp at p
    | cons y ys =>
      obtain ⟨rfl,h⟩ := List.cons.inj e
      exact ⟨ys,rfl,h⟩
  | cons x xs ih =>
    cases c with
    | nil => simp at p
    | cons y ys =>
      obtain ⟨rfl,h⟩ := List.cons.inj e
      obtain ⟨g,u,v⟩ := ih ys h (by simpa using p)
      exact ⟨g,congrArg (x :: ·) u,v⟩

theorem coincidence {q : Verse} {i j : Path} {o w : List String}
    (x : (i,o) ∈ search.run q) (y : (j,w) ∈ search.run q) (e : i.1 < j.1) :
    ∃ a s g t d, q.tokens = a ++ .particle s :: (g ++ .particle t :: d) ∧
      i.1 = a.length ∧ j.1 = a.length + 1 + g.length ∧
      (o = w ↔ SameRun s t (words g)) := by
  obtain ⟨a,s,b,l,f,u⟩ := (search.checked ..).mp x
  obtain ⟨c,t,d,r,k,v⟩ := (search.checked ..).mp y
  obtain ⟨g,rfl,rfl⟩ := ordered a b c d s t (l.symm.trans r) (by omega)
  refine ⟨a,s,g,t,d,l,f,by rw [k]; simp; omega,?_⟩
  rw [((reading ..).mp u).2.2,((reading ..).mp v).2.2]
  simpa only [output,lineAt,words,List.map_append,List.map_cons,original,
    List.append_assoc,List.cons_append,List.nil_append,text] using
      locations (words a) (words d) s t (words g)

def Joined (q : Verse) :=
  ∀ s, Token.particle s ∈ q.tokens → s.connected = true

theorem recovered {q : Verse} (h : Joined q) {i j : Path} {o : List String}
    (x : (i,o) ∈ search.run q) (y : (j,o) ∈ search.run q) : i.1 = j.1 := by
  have different (a b : Path) (u : (a,o) ∈ search.run q) (v : (b,o) ∈ search.run q)
      (e : a.1 < b.1) : False := by
    obtain ⟨_,s,_,_,_,k,_,_,r⟩ := coincidence u v e
    have f := h s (by rw [k]; simp)
    exact Bool.noConfusion (f.symm.trans (r.mp rfl).1)
  exact Nat.le_antisymm (Nat.le_of_not_gt (different j i y x))
    (Nat.le_of_not_gt (different i j x y))

end Panini.Whole.Verse
