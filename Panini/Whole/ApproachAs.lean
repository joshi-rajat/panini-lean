import Panini.Whole.ApproachStem

/-!
# Factor the left result out of a joined contact

The grammar sees the actual following stem, including its vowel and
any further material. Check that what we remove is exactly its suffix.
-/

namespace Panini.Whole.Approach
open Batch
open B126 (Form)

def takeLeft (right w : String) :=
  String.mk (w.data.take (w.data.length - right.data.length))

theorem crop (u v : String) : takeLeft v (u ++ v) = u := by
  simp [takeLeft,String.data_append]

def joins (b : String) (s : Stem) (ys : Form) :=
  ((Khar.Edge.grammar Khar.Edge.standard).outputs (atRight b s ys)).map
    (takeLeft (Ru.spell (s.sounds ++ ys)))

theorem detach (b : String) (s : Stem) (ys : Form) (c : Consonant s)
    (h : ys.head?.any (fun p => Khar.group p == .hiss) = false) :
    joins b s ys = (table s).map (b ++ ·) := by
  simp [joins,sameContact b s ys c h,List.map_map,Function.comp_def,crop]

/-- Changing the second word's ending cannot change the first result.
The two permissible continuations include a multi-phone ending whose
initial segment is unchanged, and an ending beginning with o. -/
theorem stable (b : String) (s : Stem) (c : Consonant s) (xs ys : Form) :
    joins b s (.p .a :: xs) = joins b s (.p .o :: ys) := by
  rw [detach _ _ _ c (by rfl),detach _ _ _ c (by rfl)]

def endings (s : Stem) :=
  if Consonant s then joins "" s [.p .a] else []

theorem endings_eq {s} (c : Consonant s) : endings s = table s := by
  simp [endings,c,detach "" s [.p .a] c (by rfl)]

def Small (xs : List String) :=
  (∃ x, xs = [x]) ∨ (∃ x y, xs = [x,y] ∧ x.data.length = y.data.length ∧ x ≠ y)

theorem small (s : Stem) : Small (table s) := by
  unfold table
  split
  · unfold hardTable
    split
    · exact .inl ⟨_,rfl⟩
    · split <;> first | exact .inl ⟨_,rfl⟩ | exact .inr ⟨_,_,rfl,rfl,by decide⟩
  · exact .inl ⟨_,rfl⟩

theorem one_two {xs} (h : Small xs) : xs.length = 1 ∨ xs.length = 2 := by
  rcases h with ⟨_,rfl⟩|⟨_,_,rfl,_⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem multiple (s : Stem) :
    (table s).length = 2 ↔ cluster s = false ∧
    Khar.group s.first ∈ [Khar.Class.hiss,.back,.lip] := by
  unfold table
  generalize cluster s = q
  cases s.first with
  | p x => cases x <;> cases q <;> decide
  | _ => cases q <;> decide

end Panini.Whole.Approach
