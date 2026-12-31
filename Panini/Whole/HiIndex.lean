import Panini.Whole.HiContour

namespace Panini.Whole.CausalHi
open Batch Certified SentenceAccent Repetition.Finite
open B183 (Contour Tone nighata)

def count (w : Word) (xs : List Site) :=
  if check w xs then (table (bits xs)).2.size else 0

def find (w : Word) (xs : List Site) (i : Nat) : Option (List Contour) :=
  if check w xs then ((table (bits xs)).2.get i).map (decode xs) else none

theorem length (w : Word) (xs : List Site) : count w xs = (contours w xs).length := by
  cases h : check w xs <;> simp [h,count,contours,(indexed (bits xs)).2.1]

theorem formula {w : Word} {xs : List Site} (a : Eligible w xs) :
    count w xs + (if false ∈ bits xs then 0 else 1) = 2 ^ (bits xs).count true := by
  rw [count,if_pos ((eligible ..).mpr a),(indexed (bits xs)).2.1]
  exact count_joint _

theorem at_index (w : Word) (xs : List Site) (i : Nat) :
    find w xs i = (contours w xs)[i]? := by
  cases h : check w xs <;> simp [h,find,contours,(indexed (bits xs)).2.2]

theorem overflow (w : Word) (xs : List Site) (i : Nat) :
    find w xs i = none ↔ count w xs ≤ i := by
  rw [at_index,length,List.getElem?_eq_none_iff]

theorem bijective (w : Word) (xs : List Site) (ps : List Contour) :
    Joint w xs ps ↔ ∃ i, find w xs i = some ps ∧ ∀ j, find w xs j = some ps → j = i := by
  simp only [at_index,← exact,List.mem_iff_getElem?]
  exact ⟨fun ⟨i,p⟩ => ⟨i,p,fun _ q => Stack.one_index (unique ..) q p⟩,
    fun ⟨i,p,_⟩ => ⟨i,p⟩⟩

theorem keep_all (xs : List Site) :
    Each xs (xs.map (·.verb.contour)) ∧
    List.zipWith row xs (xs.map (·.verb.contour)) = xs.map keep := by
  induction xs with
  | nil => exact ⟨trivial,rfl⟩
  | cons x xs ih =>
    refine ⟨⟨.inl rfl,ih.1⟩,?_⟩
    simp only [List.map_cons,List.zipWith_cons_cons,ih.2]
    rfl

theorem progress (w : Word) (xs : List Site) :
    Eligible w xs ↔ ∃ ps, Joint w xs ps := by
  constructor
  · intro h
    obtain ⟨e,k⟩ := keep_all xs
    exact ⟨_,h.1,e,by rw [k]; exact h.2⟩
  · rintro ⟨ps,h⟩
    exact ((reduce ..).mp h).1

theorem nonzero (w : Word) (xs : List Site) : 0 < count w xs ↔ Eligible w xs := by
  rw [progress,length,List.length_pos_iff]
  simp only [← exact]
  exact ⟨List.exists_mem_of_ne_nil _,fun ⟨p,h⟩ e => by simp [e] at h⟩

end Panini.Whole.CausalHi
