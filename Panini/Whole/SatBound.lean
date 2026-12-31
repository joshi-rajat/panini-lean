import Panini.Whole.SatReader

/-!
# Sharp ambiguity bound on participial objects

This question counts analyses, not case labels. Three different
lexical analyses are possible even when all three are accusatives.
The open ordinary-stem analysis is intentional.
-/

namespace Panini.Whole.Participle
open Batch Nouns Capacity Unknown
open B063 (Case Count)

def triple : List String := ["rājānam","śvānam","yuvānam","ātmānam","panthānam","manthānam"]

def fits (c : Case) := c == .acc || c == .gen

def pool (w : String) := (envelope w).filter fun r => fits r.2.1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2300000 in
private theorem finite :
    ∀ x ∈ grid, (pool x.1).length ≤ 3 ∧ ((pool x.1).length = 3 → x.1 ∈ triple) := by
  decide +kernel

private theorem ordinary :
    ∀ t ∈ Collision.inventory, ((codes (key t)).filter fun q => fits q.2.2.1).length ≤ 2 := by
  decide +kernel

private theorem three :
    ∀ w ∈ triple, ((identify w).filter fun r => r.2.1 == .acc).length = 3 := by
  decide +kernel

theorem included {i : Object} {w : String} {r : Reading} (h : r ∈ analyses i w) :
    r ∈ identify w ∧ Ready i ∧ fits r.2.1 = true := by
  obtain ⟨k,a,b|⟨_,b⟩⟩ := (analysis _ _ r.1 r.2.1 r.2.2).mp h
  · exact ⟨k,a,by simp [fits,b]⟩
  · exact ⟨k,a,by simp [fits,b]⟩

theorem upper (i : Object) (w : String) :
    (analyses i w).length ≤ 3 ∧ ((analyses i w).length = 3 → Ready i ∧ w ∈ triple) := by
  by_cases hl : analyses i w = []
  · simp [hl]
  obtain ⟨r,v⟩ := List.exists_mem_of_ne_nil _ hl
  have a := included v
  have nd : (analyses i w).Nodup := (Lexical.limited aligned i w).1
  by_cases alt : ∃ r c n, (Entry.alternating r,c,n) ∈ identify w
  · obtain ⟨r,c,n,h⟩ := alt
    obtain ⟨b,f⟩ := finite _ (alternating h)
    have l := bound_by_cover nd (pool w)
      (fun _ m => List.mem_filter.mpr ⟨cover w (included m).1,(included m).2.2⟩)
    exact ⟨Nat.le_trans l b,fun z => ⟨a.2.1,f (Nat.le_antisymm b (z ▸ l))⟩⟩
  obtain ⟨t,k⟩ : ∃ t, Fits w t := by
    rcases r with ⟨e,c,n⟩
    cases e with
    | alternating r => exact (alt ⟨r,c,n,a.1⟩).elim
    | ordinary _ _ =>
      obtain ⟨t,k,_⟩ := represent a.1
      exact ⟨t,k⟩
  let xs := (codes (key t)).filter fun q => fits q.2.2.1
  have h : analyses i w ⊆ xs.map (read w) := by
    rintro ⟨e,c,n⟩ m
    obtain ⟨j,_,b⟩ := included m
    cases e with
    | alternating r => exact (alt ⟨r,c,n,j⟩).elim
    | ordinary s g =>
      obtain ⟨u,f,x⟩ := represent j
      rw [same f k] at x
      obtain ⟨q,y,z⟩ := List.mem_map.mp x
      refine List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨y,?_⟩,z⟩
      rw [← z] at b
      exact b
  have hle := bound_by_cover nd _ h
  rw [List.length_map] at hle
  have u := Nat.le_trans hle (ordinary _ k.1)
  omega

theorem lower (i : Object) (w : String) (h : Ready i) (v : w ∈ triple) :
    3 ≤ (analyses i w).length := by
  rw [← three w v]
  apply bound_by_cover ((Unknown.nodup _).filter _)
  rintro ⟨e,c,n⟩ m
  obtain ⟨b,a⟩ := List.mem_filter.mp m
  exact (analysis _ _ _ _ _).mpr ⟨b,h,.inl (beq_iff_eq.mp a)⟩

-- connects: Panini.Whole.SatReader | Panini.Whole.Bound | sharp | Bound the number of replayable analyses for any spelling and characterize every case of equality.
theorem sharp (i : Object) (w : String) :
    (histories i w).length ≤ 3 ∧
    ((histories i w).length = 3 ↔ Ready i ∧ w ∈ triple) := by
  have e : (histories i w).length = (analyses i w).length :=
    (Lexical.bound aligned false i w).1
  rw [e]
  have b := upper i w
  exact ⟨b.1,b.2,fun t => Nat.le_antisymm b.1 (lower _ _ t.1 t.2)⟩

end Panini.Whole.Participle
