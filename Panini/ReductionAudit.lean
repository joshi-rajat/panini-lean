import Panini.ReductionCheck

/-!
Kernel certificates for the source graph, in small blocks to bound
the memory required for reduction. The proposed counts are checked
against the link lists themselves.
-/

namespace Panini.Reduction
open ReadingList

private theorem b0 : (block 0).all check = true ∧
    part earlier 0 = 60 ∧ part kept 0 = 41 := by decide +kernel
private theorem b1 : (block 1).all check = true ∧
    part earlier 1 = 89 ∧ part kept 1 = 49 := by decide +kernel
private theorem b2 : (block 2).all check = true ∧
    part earlier 2 = 98 ∧ part kept 2 = 57 := by decide +kernel
private theorem b3 : (block 3).all check = true ∧
    part earlier 3 = 125 ∧ part kept 3 = 63 := by decide +kernel
private theorem b4 : (block 4).all check = true ∧
    part earlier 4 = 209 ∧ part kept 4 = 64 := by decide +kernel
private theorem b5 : (block 5).all check = true ∧
    part earlier 5 = 245 ∧ part kept 5 = 64 := by decide +kernel
private theorem b6 : (block 6).all check = true ∧
    part earlier 6 = 386 ∧ part kept 6 = 64 := by decide +kernel
private theorem b7 : (block 7).all check = true ∧
    part earlier 7 = 176 ∧ part kept 7 = 65 := by decide +kernel
private theorem b8 : (block 8).all check = true ∧
    part earlier 8 = 126 ∧ part kept 8 = 56 := by decide +kernel
private theorem b9 : (block 9).all check = true ∧
    part earlier 9 = 175 ∧ part kept 9 = 61 := by decide +kernel
private theorem b10 : (block 10).all check = true ∧
    part earlier 10 = 389 ∧ part kept 10 = 64 := by decide +kernel
private theorem b11 : (block 11).all check = true ∧
    part earlier 11 = 439 ∧ part kept 11 = 64 := by decide +kernel
private theorem b12 : (block 12).all check = true ∧
    part earlier 12 = 555 ∧ part kept 12 = 64 := by decide +kernel
private theorem b13 : (block 13).all check = true ∧
    part earlier 13 = 474 ∧ part kept 13 = 64 := by decide +kernel
private theorem b14 : (block 14).all check = true ∧
    part earlier 14 = 464 ∧ part kept 14 = 64 := by decide +kernel
private theorem b15 : (block 15).all check = true ∧
    part earlier 15 = 521 ∧ part kept 15 = 64 := by decide +kernel
private theorem b16 : (block 16).all check = true ∧
    part earlier 16 = 508 ∧ part kept 16 = 64 := by decide +kernel
private theorem b17 : (block 17).all check = true ∧
    part earlier 17 = 400 ∧ part kept 17 = 64 := by decide +kernel
private theorem b18 : (block 18).all check = true ∧
    part earlier 18 = 410 ∧ part kept 18 = 64 := by decide +kernel
private theorem b19 : (block 19).all check = true ∧
    part earlier 19 = 411 ∧ part kept 19 = 64 := by decide +kernel
private theorem b20 : (block 20).all check = true ∧
    part earlier 20 = 466 ∧ part kept 20 = 64 := by decide +kernel
private theorem b21 : (block 21).all check = true ∧
    part earlier 21 = 578 ∧ part kept 21 = 64 := by decide +kernel
private theorem b22 : (block 22).all check = true ∧
    part earlier 22 = 541 ∧ part kept 22 = 64 := by decide +kernel
private theorem b23 : (block 23).all check = true ∧
    part earlier 23 = 494 ∧ part kept 23 = 64 := by decide +kernel
private theorem b24 : (block 24).all check = true ∧
    part earlier 24 = 526 ∧ part kept 24 = 65 := by decide +kernel
private theorem b25 : (block 25).all check = true ∧
    part earlier 25 = 552 ∧ part kept 25 = 64 := by decide +kernel
private theorem b26 : (block 26).all check = true ∧
    part earlier 26 = 571 ∧ part kept 26 = 64 := by decide +kernel
private theorem b27 : (block 27).all check = true ∧
    part earlier 27 = 554 ∧ part kept 27 = 64 := by decide +kernel
private theorem b28 : (block 28).all check = true ∧
    part earlier 28 = 513 ∧ part kept 28 = 64 := by decide +kernel
private theorem b29 : (block 29).all check = true ∧
    part earlier 29 = 535 ∧ part kept 29 = 64 := by decide +kernel
private theorem b30 : (block 30).all check = true ∧
    part earlier 30 = 566 ∧ part kept 30 = 64 := by decide +kernel
private theorem b31 : (block 31).all check = true ∧
    part earlier 31 = 516 ∧ part kept 31 = 64 := by decide +kernel
private theorem b32 : (block 32).all check = true ∧
    part earlier 32 = 466 ∧ part kept 32 = 64 := by decide +kernel
private theorem b33 : (block 33).all check = true ∧
    part earlier 33 = 490 ∧ part kept 33 = 64 := by decide +kernel
private theorem b34 : (block 34).all check = true ∧
    part earlier 34 = 509 ∧ part kept 34 = 64 := by decide +kernel
private theorem b35 : (block 35).all check = true ∧
    part earlier 35 = 465 ∧ part kept 35 = 64 := by decide +kernel
private theorem b36 : (block 36).all check = true ∧
    part earlier 36 = 487 ∧ part kept 36 = 64 := by decide +kernel
private theorem b37 : (block 37).all check = true ∧
    part earlier 37 = 568 ∧ part kept 37 = 64 := by decide +kernel
private theorem b38 : (block 38).all check = true ∧
    part earlier 38 = 186 ∧ part kept 38 = 61 := by decide +kernel
private theorem b39 : (block 39).all check = true ∧
    part earlier 39 = 205 ∧ part kept 39 = 62 := by decide +kernel
private theorem b40 : (block 40).all check = true ∧
    part earlier 40 = 166 ∧ part kept 40 = 62 := by decide +kernel
private theorem b41 : (block 41).all check = true ∧
    part earlier 41 = 132 ∧ part kept 41 = 63 := by decide +kernel
private theorem b42 : (block 42).all check = true ∧
    part earlier 42 = 135 ∧ part kept 42 = 64 := by decide +kernel
private theorem b43 : (block 43).all check = true ∧
    part earlier 43 = 198 ∧ part kept 43 = 67 := by decide +kernel
private theorem b44 : (block 44).all check = true ∧
    part earlier 44 = 186 ∧ part kept 44 = 66 := by decide +kernel
private theorem b45 : (block 45).all check = true ∧
    part earlier 45 = 161 ∧ part kept 45 = 64 := by decide +kernel
private theorem b46 : (block 46).all check = true ∧
    part earlier 46 = 179 ∧ part kept 46 = 64 := by decide +kernel
private theorem b47 : (block 47).all check = true ∧
    part earlier 47 = 278 ∧ part kept 47 = 64 := by decide +kernel
private theorem b48 : (block 48).all check = true ∧
    part earlier 48 = 286 ∧ part kept 48 = 64 := by decide +kernel
private theorem b49 : (block 49).all check = true ∧
    part earlier 49 = 242 ∧ part kept 49 = 64 := by decide +kernel
private theorem b50 : (block 50).all check = true ∧
    part earlier 50 = 164 ∧ part kept 50 = 64 := by decide +kernel
private theorem b51 : (block 51).all check = true ∧
    part earlier 51 = 185 ∧ part kept 51 = 64 := by decide +kernel
private theorem b52 : (block 52).all check = true ∧
    part earlier 52 = 198 ∧ part kept 52 = 64 := by decide +kernel
private theorem b53 : (block 53).all check = true ∧
    part earlier 53 = 267 ∧ part kept 53 = 64 := by decide +kernel
private theorem b54 : (block 54).all check = true ∧
    part earlier 54 = 176 ∧ part kept 54 = 64 := by decide +kernel
private theorem b55 : (block 55).all check = true ∧
    part earlier 55 = 163 ∧ part kept 55 = 64 := by decide +kernel
private theorem b56 : (block 56).all check = true ∧
    part earlier 56 = 193 ∧ part kept 56 = 62 := by decide +kernel
private theorem b57 : (block 57).all check = true ∧
    part earlier 57 = 292 ∧ part kept 57 = 64 := by decide +kernel
private theorem b58 : (block 58).all check = true ∧
    part earlier 58 = 219 ∧ part kept 58 = 64 := by decide +kernel
private theorem b59 : (block 59).all check = true ∧
    part earlier 59 = 295 ∧ part kept 59 = 64 := by decide +kernel
private theorem b60 : (block 60).all check = true ∧
    part earlier 60 = 398 ∧ part kept 60 = 64 := by decide +kernel
private theorem b61 : (block 61).all check = true ∧
    part earlier 61 = 281 ∧ part kept 61 = 64 := by decide +kernel
private theorem b62 : (block 62).all check = true ∧
    part earlier 62 = 48 ∧ part kept 62 = 15 := by decide +kernel

private theorem groups : List.range 63 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62] := by decide

theorem verified (i : Nat) (hi : i < 3983) : check i = true := by
  have h : (List.range 63).all (fun b => (block b).all check) = true := by
    rw [groups]
    simp only [List.all_cons,List.all_nil,Bool.true_and,
      b0.1, b1.1, b2.1, b3.1, b4.1, b5.1, b6.1,
    b7.1, b8.1, b9.1, b10.1, b11.1, b12.1, b13.1,
    b14.1, b15.1, b16.1, b17.1, b18.1, b19.1, b20.1,
    b21.1, b22.1, b23.1, b24.1, b25.1, b26.1, b27.1,
    b28.1, b29.1, b30.1, b31.1, b32.1, b33.1, b34.1,
    b35.1, b36.1, b37.1, b38.1, b39.1, b40.1, b41.1,
    b42.1, b43.1, b44.1, b45.1, b46.1, b47.1, b48.1,
    b49.1, b50.1, b51.1, b52.1, b53.1, b54.1, b55.1,
    b56.1, b57.1, b58.1, b59.1, b60.1, b61.1, b62.1]
  exact List.all_eq_true.mp
    (List.all_eq_true.mp h (i/64) (List.mem_range.mpr (by omega))) i
      ((mem_block ..).mpr ⟨hi,rfl⟩)

theorem totals : size earlier = 20890 ∧ size kept = 3923 := by
  unfold size
  rw [groups]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    b0.2.1, b1.2.1, b2.2.1, b3.2.1, b4.2.1, b5.2.1, b6.2.1,
    b7.2.1, b8.2.1, b9.2.1, b10.2.1, b11.2.1, b12.2.1, b13.2.1,
    b14.2.1, b15.2.1, b16.2.1, b17.2.1, b18.2.1, b19.2.1, b20.2.1,
    b21.2.1, b22.2.1, b23.2.1, b24.2.1, b25.2.1, b26.2.1, b27.2.1,
    b28.2.1, b29.2.1, b30.2.1, b31.2.1, b32.2.1, b33.2.1, b34.2.1,
    b35.2.1, b36.2.1, b37.2.1, b38.2.1, b39.2.1, b40.2.1, b41.2.1,
    b42.2.1, b43.2.1, b44.2.1, b45.2.1, b46.2.1, b47.2.1, b48.2.1,
    b49.2.1, b50.2.1, b51.2.1, b52.2.1, b53.2.1, b54.2.1, b55.2.1,
    b56.2.1, b57.2.1, b58.2.1, b59.2.1, b60.2.1, b61.2.1, b62.2.1,
    b0.2.2, b1.2.2, b2.2.2, b3.2.2, b4.2.2, b5.2.2, b6.2.2,
    b7.2.2, b8.2.2, b9.2.2, b10.2.2, b11.2.2, b12.2.2, b13.2.2,
    b14.2.2, b15.2.2, b16.2.2, b17.2.2, b18.2.2, b19.2.2, b20.2.2,
    b21.2.2, b22.2.2, b23.2.2, b24.2.2, b25.2.2, b26.2.2, b27.2.2,
    b28.2.2, b29.2.2, b30.2.2, b31.2.2, b32.2.2, b33.2.2, b34.2.2,
    b35.2.2, b36.2.2, b37.2.2, b38.2.2, b39.2.2, b40.2.2, b41.2.2,
    b42.2.2, b43.2.2, b44.2.2, b45.2.2, b46.2.2, b47.2.2, b48.2.2,
    b49.2.2, b50.2.2, b51.2.2, b52.2.2, b53.2.2, b54.2.2, b55.2.2,
    b56.2.2, b57.2.2, b58.2.2, b59.2.2, b60.2.2, b61.2.2, b62.2.2]
  exact ⟨rfl,rfl⟩

end Panini.Reduction
