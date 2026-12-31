import Panini.Whole.TinGround

namespace Panini.Whole.Tin
open Batch Certified SentenceAccent
open B183 (Contour Tone Treatment nighata realize)

/-!
8.1.30 may depend on two different particles. Making protection
optional for one hanta does not remove a second, independent yat.
The same issue arises for an immediate and a distant comparison.
Positions are counted outward, first on the left, then on the right.
-/

def isolate (i j : Nat) (w : Word) : Word :=
  if j = i then w else {w with link := .none}

def focus (f : Frame) (i : Nat) : Frame :=
  {f with left := f.left.mapIdx (isolate i)
          right := f.right.mapIdx (fun j => isolate i (f.left.length + j))}

theorem indexed (f : Frame) (i j : Nat) :
    (surrounding (focus f i))[j]? =
    (surrounding f)[j]?.map (isolate i j) := by
  unfold surrounding focus
  dsimp
  by_cases a : j < f.left.length
  · rw [List.getElem?_append_left (by simpa using a),List.getElem?_append_left a,
      List.getElem?_mapIdx]
  · have k := Nat.le_of_not_lt a
    rw [List.getElem?_append_right (by simpa using k),List.getElem?_append_right k,
      List.getElem?_mapIdx,List.length_mapIdx,Nat.add_sub_of_le k]

theorem sameKind (i j : Nat) (w : Word) : (isolate i j w).kind = w.kind := by
  unfold isolate
  split <;> rfl

theorem eligibility (f : Frame) (i : Nat) :
    candidate (focus f i) = candidate f := by
  unfold candidate focus
  dsimp
  cases f.left <;> simp [List.mapIdx_cons,sameKind]

theorem one_link (f : Frame) (i : Nat) (P : Word → Prop) :
    Linked (focus f i) P ↔
      ∃ w, (surrounding f)[i]? = some w ∧ w.link = .direct ∧ P w := by
  have characterization (x : Frame) :
      Linked x P ↔ ∃ w, w ∈ surrounding x ∧ w.link = .direct ∧ P w := by
    simp only [Linked,Nearby,surrounding,List.mem_append]
  rw [characterization]
  constructor
  · rintro ⟨w,h,e,k⟩
    obtain ⟨j,l⟩ := List.mem_iff_getElem?.mp h
    rw [indexed] at l
    cases r : (surrounding f)[j]? with
    | none => simp [r] at l
    | some v =>
      simp only [r,Option.map,Option.some.injEq] at l
      subst w
      by_cases t : j = i
      · subst j
        exact ⟨v,r,by simpa [isolate] using e,by simpa [isolate] using k⟩
      · simp [isolate,t] at e
  · rintro ⟨w,h,e,k⟩
    exact ⟨w,List.mem_iff_getElem?.mpr ⟨i,by rw [indexed,h]; simp [isolate]⟩,e,k⟩

theorem witness (f : Frame) (P : Word → Prop) :
    Linked f P ↔ ∃ i < (surrounding f).length, Linked (focus f i) P := by
  simp only [one_link]
  constructor
  · rintro ⟨w,h,e,k⟩
    have u : w ∈ surrounding f := List.mem_append.mpr h
    obtain ⟨i,v⟩ := List.mem_iff_getElem?.mp u
    obtain ⟨t,_⟩ := List.getElem?_eq_some_iff.mp v
    exact ⟨i,t,w,v,e,k⟩
  · rintro ⟨i,_,w,h,e,k⟩
    exact ⟨w,List.mem_append.mp (List.mem_iff_getElem?.mpr ⟨i,h⟩),e,k⟩

theorem candidate_focus (f : Frame) (i : Nat) :
    Candidate (focus f i) ↔ Candidate f := by
  rw [← Repetition.Finite.eligible,eligibility,Repetition.Finite.eligible]

/-- The Vedic restriction applies to following links under earlier
rules. A true ellipsis is still tested against *all* spoken words. -/
def earlier (f : Frame) : Frame :=
  {f with right := if f.vedic then [] else f.right}

theorem candidate_earlier (f : Frame) : Candidate (earlier f) ↔ Candidate f := Iff.rfl

end Panini.Whole.Tin
