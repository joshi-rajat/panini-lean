import Panini.Whole.VipsaGuess

/-!
# Separate spelling possibilities from contextual evidence

A text-only analysis claims there exists a supporting context,
without claiming that the words or the predication are attested.
-/

namespace Panini.Whole.Vipsa
open Batch Nominal
open Near (Soft)
open B183 (Contour)

def template (t : String) : Key := ⟨0,.quality,t⟩
def sample (t : String) : Scene := ⟨[0,1],[(template t,0),(template t,1)]⟩

theorem sample_true (t : String) : Covers (sample t) (template t) := by
  refine ⟨.inr rfl,⟨0,by simp [sample],1,by simp [sample],by decide⟩,?_⟩
  intro j h
  simp [sample] at h
  rcases h with rfl | rfl <;> simp [sample]

def possible (w s t : String) := check (sample t) w s (template t)

def Shape (w s t : String) :=
  (Grammar.Phonemes.readIAST s ≠ []) ∧ Soft s ∧ Soft t ∧
    ∃ b d, BaseOf s b ∧ BaseOf t d ∧ w = display b d

theorem decompose (x : Scene) (w s : String) (k : Key) :
    (∃ ts, Expresses ⟨x,s,ts⟩ k w) ↔
      Covers x k ∧ k.relation = .quality ∧ Shape w s k.predicate := by
  rw [Shape,available x]
  constructor
  · rintro ⟨ts,⟨q,j,y,u,v⟩,a⟩
    exact ⟨q,j,⟨ts,y⟩,u,v,a⟩
  · rintro ⟨q,j,⟨ts,y⟩,u,v,a⟩
    exact ⟨ts,⟨q,j,y,u,v⟩,a⟩

theorem possible_iff (w s t : String) : possible w s t = true ↔ Shape w s t := by
  rw [possible,checked,decompose,and_iff_right (sample_true t),and_iff_right (show (template t).relation = .quality from rfl)]
  rfl

def scan (w : String) :=
  Unknown.unique (((List.range (capacity w)).map (guess w)).filter fun (s,t) =>
    possible w s t)

theorem text (w s t : String) : (s,t) ∈ scan w ↔ Shape w s t := by
  simp only [scan,Unknown.mem_unique,List.mem_filter,possible_iff]
  refine and_iff_right_of_imp ?_
  rintro ⟨_,j,_,b,d,q,g,rfl⟩
  have a : Cut s (display b d) := ⟨b,d,q,g.2.1,j,rfl⟩
  exact List.mem_map.mpr ⟨_,List.mem_range.mpr (bounded a),guessed q g j⟩

theorem contextual (x : Scene) (w s : String) (k : Key) :
    (k,s) ∈ parse x w ↔
      Covers x k ∧ k.relation = .quality ∧ (s,k.predicate) ∈ scan w := by
  rw [inverse false,text]
  simp only [language,decompose]

theorem whole (a : Bool) (w s t : String) :
    (s,t) ∈ scan w ↔ ∃ x k ts q, (q,w) ∈ run a ⟨x,s,ts⟩ ∧ q.key = k ∧ k.predicate = t := by
  constructor
  · intro j
    have h := (contextual (sample t) w s (template t)).mpr ⟨sample_true t,rfl,j⟩
    obtain ⟨ts,p,v,f⟩ := (inverse a ..).mp h
    exact ⟨_,_,ts,p,v,f,rfl⟩
  · rintro ⟨x,k,ts,q,v,f,rfl⟩
    exact ((contextual x w s k).mp ((inverse a ..).mpr ⟨ts,q,v,f⟩)).2.2


theorem limited (w : String) : (scan w).Nodup ∧ (scan w).length ≤ capacity w := by
  have nd : (scan w).Nodup := Unknown.nodup _
  have sub : scan w ⊆ (List.range (capacity w)).map (guess w) := by
    intro a h
    rw [scan,Unknown.mem_unique] at h
    exact (List.mem_filter.mp h).1
  exact ⟨nd,by simpa using Capacity.bound_by_cover nd _ sub⟩

theorem included (x : Scene) (w : String) :
    subjects x w ⊆ (scan w).map Prod.fst := by
  intro s h
  obtain ⟨k,ts,p⟩ := (proposed ..).mp h
  have j := ((decompose x w s k).mp ⟨ts,p⟩).2.2
  exact List.mem_map.mpr ⟨(s,k.predicate),(text ..).mpr j,rfl⟩

-- connects: Panini.Whole.VipsaGuess | Panini.Whole.VipsaWitness | tight | The text-only inverse reaches its length bound with pairwise distinct recovered subject stems.
theorem tight (n : Nat) :
    (Grid.word n).data.length = 4*n + 3 ∧
    (scan (Grid.word n)).length = n ∧ (subjects (Grid.facts n) (Grid.word n)).length = n := by
  obtain ⟨j,f⟩ := Grid.sharp n
  have h := Capacity.bound_by_cover (l := subjects (Grid.facts n) (Grid.word n))
    (Unknown.nodup _) _ (included ..)
  rw [List.length_map,j] at h
  exact ⟨Grid.length n,Nat.le_antisymm (Nat.le_trans (limited _).2 (Nat.le_of_eq f)) h,j⟩

end Panini.Whole.Vipsa
