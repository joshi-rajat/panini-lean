import Panini.Whole.DeclInverse
import Panini.Whole.DeclChartCount

/-!
# Count and retrieve readings without materializing the whole list

The numerical table adds the number of readings at each possible next
cut, weighted by the number of eligible tags for that cut. It uses
n(n+1)/2 local scanner calls for n characters after the verb and
adverb tail have been removed. This counts calls, not running time.
The reader still has to examine substrings and do integer arithmetic.
Ranks start at zero. There is no arbitrary search cap.
-/
namespace Panini.Whole.DeclFast
open Batch Certified
open DeclListen (read Reading header)
open DeclChunk (Tag)
open DrinkGrade (Cue)
open Sight (Event)
open B063 (Count)

def count (w : String) :=
  match header w with
  | none => 0
  | some (u,_,_,m) =>
    if u = "" then 0 else DeclChartCount.count (DeclChunk.read m) true u.data

def unrank (w : String) (k : Nat) : Option Reading :=
  (header w).bind fun h => if h.1 = "" then none else
    (DeclChartCount.unrank (DeclChunk.read h.2.2.2) true h.1.data k).map (·,h.2)

theorem exact (w : String) : count w = (read w).length := by
  unfold count DeclListen.read
  cases header w with
  | none => rfl
  | some p =>
    rcases p with ⟨u,q,e,m⟩
    by_cases h : u = "" <;> simp [h,DeclChartCount.exact,DeclListen.blocks]

theorem at_index (w : String) (k : Nat) : unrank w k = (read w)[k]? := by
  unfold unrank DeclListen.read
  cases header w with
  | none => simp
  | some p =>
    rcases p with ⟨u,q,e,m⟩
    by_cases h : u = "" <;> simp [h,DeclChartCount.unrank_eq,DeclListen.blocks]

theorem outside (w : String) (k : Nat) : unrank w k = none ↔ count w ≤ k := by
  rw [at_index,exact,List.getElem?_eq_none_iff]

-- connects: Panini.Whole.DeclChartCount | Panini.Whole.DeclInverse | gets | An in-range item determines one realizable scene reading and every realizable reading is returned at an index.
theorem gets (t : Tense.Calendar) (p : Tense.Present t) (w : String) (zs : List Tag)
    (q : Cue) (e : Event) (m : Count) :
    (∃ k, unrank w k = some (zs,q,e,m)) ↔ DeclInverse.Realizes t w zs q e m := by
  simp only [at_index,← List.mem_iff_getElem?,DeclInverse.inverse,p,true_and]

theorem unique {w : String} {r : Reading} {i j : Nat}
    (a : unrank w i = some r) (b : unrank w j = some r) : i = j := by
  rw [at_index] at a b
  obtain ⟨hi,x⟩ := List.getElem?_eq_some_iff.mp a
  obtain ⟨hj,y⟩ := List.getElem?_eq_some_iff.mp b
  have h := List.pairwise_iff_getElem.mp (DeclListen.distinct w)
  rcases Nat.lt_trichotomy i j with lt|eq|gt
  · exact (h i j hi hj lt (x.trans y.symm)).elim
  · exact eq
  · exact (h j i hj hi gt (y.trans x.symm)).elim

theorem rejected (t : Tense.Calendar) (p : Tense.Present t) (w : String) :
    count w = 0 ↔ ¬∃ zs q e m, DeclInverse.Realizes t w zs q e m := by
  rw [exact,List.length_eq_zero_iff,DeclInverse.rejected t p]

end Panini.Whole.DeclFast
