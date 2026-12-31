import Panini.Whole.TiedCount

/-!
# The shared noun can be on either side

Drop the position assumption but retain the lexical link. An answer
records which group was reused. A second answer can change the breaks
only if the lengths of the two candidate bases differ by at least 19.
-/

namespace Panini.Whole.Tied
open Series StreamCut
open Sight (Sentence Side)

def search (u : Sentence) (us : List Sentence) (s : Text) :=
  (read .first u us s).map (fun v => (Side.first,v)) ++
  (read .second u us s).map (fun v => (Side.second,v))

theorem found (u : Sentence) (us : List Sentence) (s : Text) (j : Side) (v : Answer) :
    (j,v) ∈ search u us s ↔ Licensed j u us s v := by
  simp only [search,List.mem_append,List.mem_map,Prod.mk.injEq,exact]
  cases j <;> simp

theorem once (u : Sentence) (us : List Sentence) (s : Text) :
    (search u us s).Nodup := by
  rw [search,List.Nodup,List.pairwise_append,List.pairwise_map,List.pairwise_map]
  refine ⟨List.Pairwise.imp ?_ (distinct .first ..),
    List.Pairwise.imp ?_ (distinct .second ..),?_⟩
  · exact fun h e => h (Prod.mk.inj e).2
  · exact fun h e => h (Prod.mk.inj e).2
  · intro a k b m
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp k
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    simp

def total (u : Sentence) (us : List Sentence) (s : Text) :=
  count .first u us s + count .second u us s

theorem total_eq (u : Sentence) (us : List Sentence) (s : Text) :
    total u us s = (search u us s).length := by simp only [total,counted,search,
      List.length_append,List.length_map]

def positions (u : Sentence) (us : List Sentence) (s : Text) :=
  Hearing.sides.filterMap fun j =>
    if (pairs j u us).isEmpty then none else recover j u s

theorem two (u : Sentence) (us : List Sentence) (s : Text) :
    (positions u us s).length ≤ 2 := List.length_filterMap_le ..

-- connects: Panini.Whole.TiedRead | Panini.Whole.TiedCount | covers | The two candidate breaks cover precisely all jointly possible divisions even when no noun position is given.
theorem covers (u : Sentence) (us : List Sentence) (s : Text) (js : List Nat) :
    js ∈ positions u us s ↔ ∃ j v, Licensed j u us s v ∧ v.2.2 = js := by
  rw [positions,List.mem_filterMap]
  constructor
  · rintro ⟨j,_,h⟩
    split at h
    · contradiction
    · rename_i k
      have d : pairs j u us ≠ [] := by simpa using k
      obtain ⟨v,f⟩ := (possible j u us s).mpr ⟨⟨js,h⟩,d⟩
      exact ⟨j,v,f,Option.some.inj ((breaks j f).symm.trans h)⟩
  · rintro ⟨j,v,f,rfl⟩
    have d := ((possible j u us s).mp ⟨v,f⟩).2
    exact ⟨j,by cases j <;> decide,by simpa [d] using breaks j f⟩

-- connects: Panini.Whole.StreamCutWidth | Panini.Whole.TiedRead | narrow | A short difference between the two candidate base lengths forces the same breaks across both positions.
theorem narrow {u : Sentence} {us : List Sentence} {s : Text} {n : Nat}
    (h : ∀ j, n ≤ (root j u).data.length ∧ (root j u).data.length < n+19)
    {l r : List Nat} (a : l ∈ positions u us s) (b : r ∈ positions u us s) : l = r := by
  have f (js : List Nat) (d : js ∈ positions u us s) : Fixed n s 0 js := by
    obtain ⟨j,v,k,rfl⟩ := (covers ..).mp d
    exact band (by simpa using h j) ((singleton ..).mp (breaks j k))
  exact forced (f l a) (f r b)

end Panini.Whole.Tied
