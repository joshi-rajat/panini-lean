import Panini.Whole.NayaTest

/-!
# Three necessary and sufficient observations

To see why an isolated test is essential, set both competing
grounds to force the middle. Including either one hides the only
difference between the two records. The witnesses below work
even against a list containing every other test.
-/

namespace Panini.Whole.Naya

theorem necessary {ms : List Test} (h : Separates ms) (t : Test)
    (r s : Record) (a : consistent r = true) (b : consistent s = true) (d : r ≠ s)
    (k : ∀ m, m ≠ t → choices (keep r m) = choices (keep s m)) : t ∈ ms := by
  by_cases g : t ∈ ms
  · exact g
  · have e : Same ms (sample .aa r) (sample .aa s) := by
      intro m j
      rw [predict _ (sample_ok ..),predict _ (sample_ok ..),sample_record _ _ a,
        sample_record _ _ b,predicted,predicted,k m (fun u => g (u ▸ j))]
      rfl
    have z := h _ _ (sample_ok .aa r) (sample_ok .aa s) rfl e
    rw [sample_record _ _ a,sample_record _ _ b] at z
    exact (d z).elim

theorem identifies (ms : List Test) : Separates ms ↔ Includes ms := by
  refine ⟨fun h => ?_,sufficient ms⟩
  let r : Record := ⟨true,true,true,false⟩
  refine ⟨necessary h senseOnly r ⟨false,true,true,false⟩ rfl rfl (by unfold r; decide) ?_,
    necessary h objectOnly r ⟨true,false,true,false⟩ rfl rfl (by unfold r; decide) ?_,
    necessary h benefitOnly r ⟨true,true,false,false⟩ rfl rfl (by unfold r; decide) ?_⟩
  all_goals
    rintro ⟨i,j,k⟩ f
    cases i <;> cases j <;> cases k <;> first | rfl | exact (f rfl).elim

def tests := [senseOnly,objectOnly,benefitOnly]

theorem minimum :
    Separates tests ∧ tests.length = 3 ∧ ∀ ms, Separates ms → 3 ≤ ms.length := by
  refine ⟨(identifies _).mpr (by unfold Includes; decide),rfl,fun ms h => ?_⟩
  obtain ⟨a,b,c⟩ := (identifies ms).mp h
  have j := (List.mem_erase_of_ne (show objectOnly ≠ senseOnly by decide)).mpr b
  have k := (List.mem_erase_of_ne (show benefitOnly ≠ senseOnly by decide)).mpr c
  have g := (List.mem_erase_of_ne (show benefitOnly ≠ objectOnly by decide)).mpr k
  have l := List.length_pos_of_mem g
  rw [List.length_erase_of_mem j,List.length_erase_of_mem a] at l
  omega

end Panini.Whole.Naya
