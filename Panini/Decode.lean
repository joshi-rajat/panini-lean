import Panini.Design

/-!
# Find the actual interval for a sound class

Search finite lists of cut positions, without assuming distinct or
sorted cuts. An arbitrary start can be trimmed to the end of the list.
Thus a failed search genuinely rules out the requested class in this
layout. This search does not use the precomputed construction witnesses.
-/

namespace Panini.Design

abbrev Window := Nat × Nat

def extract (xs : List Sound) (w : Window) := (xs.take w.2).drop w.1

def test (xs : List Sound) (c : Code) (w : Window) : Bool :=
  let want := decode c.1 c.2
  let got := extract xs w
  decide ((∀ x ∈ want, x ∈ got) ∧ (∀ x ∈ got, x ∈ want))

def candidates (n : Nat) (ends : List Nat) : List Window :=
  ends.flatMap fun hi => (List.range (n + 1)).map fun lo => (lo,hi)

def locate (xs : List Sound) (ms : List Nat) (c : Code) : Option Window :=
  (candidates xs.length ms).find? (test xs c)

private theorem candidates_iff {n : Nat} {ms : List Nat} {w : Window} :
    w ∈ candidates n ms ↔ w.2 ∈ ms ∧ w.1 ≤ n := by
  obtain ⟨lo,hi⟩ := w
  simp [candidates, List.mem_flatMap, List.mem_map, Nat.lt_succ_iff]
  constructor
  · rintro ⟨_,m,_,le,rfl,rfl⟩
    exact ⟨m,le⟩
  · exact fun h => ⟨hi,h.1,lo,h.2,rfl,rfl⟩

private theorem test_iff {xs : List Sound} {c : Code} {w : Window} :
    test xs c w = true ↔ ∀ x, denote c x ↔ x ∈ extract xs w := by
  simp only [test, decide_eq_true_eq]
  exact ⟨fun h x => ⟨h.1 x,h.2 x⟩, fun h => ⟨fun x => (h x).mp,fun x => (h x).mpr⟩⟩

theorem locate_sound {xs ms c w} (h : locate xs ms c = some w) :
    w.2 ∈ ms ∧ w.1 ≤ xs.length ∧ ∀ x, denote c x ↔ x ∈ extract xs w := by
  have m := candidates_iff.mp (List.mem_of_find?_eq_some h)
  exact ⟨m.1, m.2, test_iff.mp (List.find?_some h)⟩

-- coverage: 1.1.71 | locate_iff | Searching a proposed list and its cut positions succeeds exactly when that list realizes the requested literal class at a specified cut.
-- connects: Panini.Markers | Panini.Table | locate_iff | Change from arbitrary logical interval endpoints to a finite list of candidate intervals and prove success and failure equivalent to the specification.
theorem locate_iff (xs : List Sound) (ms : List Nat) (c : Code) :
    (∃ w, locate xs ms c = some w) ↔ Marked xs ms (denote c) := by
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨hi,_,spec⟩ := locate_sound h
    exact ⟨_,_,hi,fun x => (spec x).trans mem_slice_iff⟩
  · rintro ⟨lo,hi,m,spec⟩
    cases h : locate xs ms c with
    | some w => exact ⟨w,rfl⟩
    | none =>
      exfalso
      let w := (min lo xs.length,hi)
      have cand : w ∈ candidates xs.length ms :=
        candidates_iff.mpr ⟨m,Nat.min_le_right ..⟩
      apply List.find?_eq_none.mp h w cand
      apply test_iff.mpr
      intro x
      rw [spec x,extract,mem_slice_iff]
      dsimp [w]
      constructor
      · rintro ⟨i,hlo,hhi,occur⟩
        exact ⟨i, by omega,hhi,occur⟩
      · rintro ⟨i,hlo,hhi,occur⟩
        have lt := (List.getElem?_eq_some_iff.mp occur).choose
        exact ⟨i, by omega,hhi,occur⟩

def accepts (xs : List Sound) (ms : List Nat) :=
  inventory.all (fun c => (locate xs ms c).isSome)

theorem accepts_iff (xs : List Sound) (ms : List Nat) :
    accepts xs ms = true ↔ Represents xs ms := by
  simp only [accepts, List.all_eq_true, Option.isSome_iff_exists, locate_iff, Represents]

-- connects: Panini.Design | Panini.Markers | all_four | The independent interval search recovers every one of the 41 literal sets from each of the four efficient layouts.
theorem all_four (d : Layout) : accepts d.word d.cuts = true :=
  (accepts_iff _ _).mpr d.correct

theorem indispensable (d : Layout) (hi : Nat) (h : hi ∈ d.cuts) :
    accepts d.word (d.cuts.erase hi) = false := by
  have minimal : Efficient d.word.length d.cuts.length := by
    rw [efficient_iff]
    cases d <;> decide
  have len := List.length_erase_of_mem h
  have pos := List.length_pos_of_mem h
  cases e : accepts d.word (d.cuts.erase hi) with
  | false => rfl
  | true =>
    have ok := (accepts_iff ..).mp e
    have := (minimal.2 _ _ ⟨_,_,ok,Nat.le_refl _,Nat.le_refl _⟩ (Nat.le_refl _) (by omega)).2
    omega

end Panini.Design
