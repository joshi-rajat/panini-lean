import Panini.Whole.CookClause

/-!
# Which information survives the joined spelling?

Recover the three grammatical numbers and the ending series. The word
cannot in general identify the intended beneficiary. The two optional
readings overlap different obligatory readings, even for a fixed event
and exactly the same three raw counts.
-/

namespace Panini.Whole.Cooking
open Batch Grammar Nominal
open Clause (counts)

def all : List Reading :=
  counts.flatMap fun i => counts.flatMap fun j => counts.flatMap fun k =>
    ([.parasmai,.atmane] : List B012.Pada).map fun p => ⟨i,j,k,p⟩

def analyze (w : String) := all.filter fun r => (reference r).contains w

theorem listed (r : Reading) : r ∈ all := by
  rcases r with ⟨i,j,k,p⟩
  simp only [all,List.mem_flatMap,List.mem_map]
  have h (b : B063.Count) : b ∈ counts := by cases b <;> decide
  exact ⟨i,h i,j,h j,k,h k,p,by cases p <;> decide,rfl⟩

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1200000 in
theorem size_and_unique :
    all.length = 54 ∧ (all.flatMap reference).length = 120 ∧
    (all.flatMap reference).Nodup := by decide +kernel

theorem filter_iff (w : String) (r : Reading) : r ∈ analyze w ↔ w ∈ reference r := by
  simp [analyze,listed]

theorem inverse (w : String) (r : Reading) : analyze w = [r] ↔ w ∈ reference r := by
  rw [← filter_iff]
  have hp := (List.pairwise_flatMap.mp size_and_unique.2.2).2.filter
    (fun q => (reference q).contains w)
  change List.Pairwise _ (analyze w) at hp
  have h := filter_iff w
  cases e : analyze w with
  | nil => simp
  | cons x xs =>
    cases xs with
    | nil => simp [eq_comm]
    | cons y ys =>
      rw [e,List.pairwise_cons] at hp
      have a := (h x).mp (by simp [e])
      have b := (h y).mp (by simp [e])
      exact False.elim (hp.1 y (by simp) w a w b rfl)

theorem recover (s : Bool) (x : Input) (w : String) :
    w ∈ (clause s).outputs x ↔ ∃ r, Reads x r ∧ analyze w = [r] := by
  simp only [produces,inverse]

theorem rejected :
    analyze "devobālenaphalaṃpācayanti" = [] ∧
    analyze "devābālenaphalaṃpācayati" = [] ∧
    analyze "devaḥbālenaphalaṃpācayati" = [] ∧
    analyze "devobālaṃphalaṃpācayati" = [] := by
  decide +kernel

def Compatible (a b : Event) :=
  Signaled a ∨ Signaled b ∨ (Benefits a ↔ Benefits b)

theorem compatible_iff (a b : Event) :
    Compatible a b ↔ ∃ p, Permits a p ∧ Permits b p := by
  constructor
  · rintro (h|h|h)
    · by_cases k : Benefits b
      · exact ⟨.atmane,benefits h,k⟩
      · exact ⟨.parasmai,.inr h,.inl k⟩
    · by_cases k : Benefits a
      · exact ⟨.atmane,k,benefits h⟩
      · exact ⟨.parasmai,.inl k,.inr h⟩
    · by_cases k : Benefits a
      · exact ⟨.atmane,k,h.mp k⟩
      · exact ⟨.parasmai,.inl k,.inl (mt h.mpr k)⟩
  · rintro ⟨p,h,k⟩
    cases p with
    | atmane => exact .inr (.inr (iff_of_true h k))
    | parasmai =>
      rcases h with h|h
      · rcases k with k|k
        · exact .inr (.inr (iff_of_false h k))
        · exact .inr (.inl k)
      · exact .inl h

-- connects: Panini.Whole.CookClause | Panini.Whole.Counts | shared | The exact overlap criterion for arbitrary events includes both optional series and all three raw counts.
theorem shared (s t : Bool) (x y : Input) :
    (∃ w, w ∈ (clause s).outputs x ∧ w ∈ (clause t).outputs y) ↔
      Domain x.a ∧ Domain y.a ∧ Frame.Same x.movers y.movers ∧
      Frame.Same x.cooks y.cooks ∧ Frame.Same x.foods y.foods ∧ Compatible x.a y.a := by
  simp only [Frame.same_iff,compatible_iff]
  constructor
  · rintro ⟨w,h,k⟩
    obtain ⟨r,⟨a,i,j,l,p⟩,u⟩ := (recover _ _ _).mp h
    obtain ⟨q,⟨b,d,e,f,g⟩,v⟩ := (recover _ _ _).mp k
    obtain rfl := List.singleton_inj.mp (u.symm.trans v)
    exact ⟨a,b,⟨_,i,d⟩,⟨_,j,e⟩,⟨_,l,f⟩,⟨_,p,g⟩⟩
  · rintro ⟨a,b,⟨i,d,e⟩,⟨j,f,g⟩,⟨k,h,l⟩,⟨p,u,v⟩⟩
    let r : Reading := ⟨i,j,k,p⟩
    obtain ⟨w,m⟩ := List.exists_mem_of_ne_nil _ (exists_word r)
    exact ⟨w,(produces _ _ _).mpr ⟨r,⟨a,d,f,h,u⟩,m⟩,
      (produces _ _ _).mpr ⟨r,⟨b,e,g,l,v⟩,m⟩⟩

def Shares (a b : Event) := ∃ w, w ∈ (clause true).outputs ⟨a,1,1,1⟩ ∧
  w ∈ (clause true).outputs ⟨b,1,1,1⟩

theorem ambiguous : Shares sample overt ∧ Shares overt principal ∧ ¬Shares sample principal := by
  have e (a b : Event) : Shares a b ↔ admit a = true ∧ admit b = true ∧
      ∃ p, p ∈ series a .eka ∧ p ∈ series b .eka := by
    simp only [Shares,shared,admitted,compatible_iff,series_iff]
    simp [Frame.Same]
  simp only [e,benefit_controls.1,benefit_controls.2.1,benefit_controls.2.2.1]
  have d : admit sample = true ∧ admit overt = true ∧ admit principal = true := by decide
  simp [d]

end Panini.Whole.Cooking
