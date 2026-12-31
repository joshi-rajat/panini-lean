import Panini.Whole.VerseCollision

/-!
# The one-syllable reading and the reading with an open junction

Both use an ṛc verse and one of the four particles. The first
reading in B181 always scans upa with an internal merger.
-/

namespace Panini.Whole.Verse
open Batch Certified Repetition

def asSyllables (p : Particle) : B181.Form :=
  (pieces p).map fun w => ⟨w,.anudatta⟩

def old (x : Line) :=
  (B181.emit .particle (.verse (before x.left x.right x.focus) x.target)
    (asSyllables x.focus.particle) false).length = 2

theorem old_iff (x : Line) :
    old x ↔ x.target = before x.left x.right x.focus + 1 := by
  have v (p : Particle) : B181.bare (asSyllables p) ∈ B181.fillers := by
    cases p <;> decide
  rw [old,B181.verseCompletion,and_iff_right rfl,and_iff_right (v _)]

def Apart (s : Site) := s.particle = .upa ∧ s.connected = false

theorem one_or_two (s : Site) :
    (Apart s ∧ gain s = 2) ∨ (¬ Apart s ∧ gain s = 1) := by
  obtain ⟨p,_,b⟩ := s
  cases p <;> cases b <;> simp [Apart,gain,added]

theorem disagreement (x : Line) (h : WellFormed x.focus) (k : x.metre = .rc) :
    ¬ (old x ↔ applyAt x = true) ↔
      Apart x.focus ∧
      (x.target = before x.left x.right x.focus + 1 ∨
       x.target = before x.left x.right x.focus + 2) := by
  rw [old_iff,permitted,Admitted,and_iff_right h,Fits,and_iff_right k,difference]
  rcases one_or_two x.focus with ⟨a,e⟩|⟨a,e⟩
  · rw [and_iff_right a,e]
    omega
  · simp [a,e,eq_comm]

def contributes (d : Nat) : Token → Bool
  | .fixed _ => false
  | .particle s => decide (s.pitch.length = B132.nuclei (key s.particle)) &&
      gain s == d

theorem count (m : Metre) (k n i : Nat) (xs : List Token) :
    (findAll m k n i xs).length = (xs.filter (eligible m k n)).length := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases e : eligible m k n x <;> simp [findAll,e,ih]

theorem number (q : Verse) :
    (search.run q).length =
      (q.tokens.filter (eligible q.metre q.target (syllables (words q.tokens)))).length := by
  have e := congrArg List.length (identical q)
  simpa [positions,indices,count] using e

theorem tally (q : Verse) (m : q.metre = .rc) (d : Nat)
    (e : q.target = syllables (words q.tokens) + d) :
    (search.run q).length = (q.tokens.filter (contributes d)).length := by
  rw [number,m,e]
  have r (n : Nat) : eligible .rc (n+d) n = contributes d := by
    funext x
    cases x with
    | fixed => rfl
    | particle s =>
      rw [Bool.eq_iff_iff]
      simp [eligible,contributes]
  rw [r]

end Panini.Whole.Verse
