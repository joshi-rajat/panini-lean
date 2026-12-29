import Panini.ScopeData

/-!
# Checking all numerical source pointers in the chosen edition

The per-row test checks that the rank is the exact maximum number of
strict source steps. The rank was proposed outside Lean. The theorem
uses only the verified local recurrence. Each block of 64 is checked
separately inside a small grid so that kernel recursion stays shallow.
-/

namespace Panini.Inheritance

open Scope ScopeData

def every (p : Nat → Bool) : Bool :=
  (List.range 63).all fun b => (List.range 64).all fun k =>
    let i := 64 * b + k
    i >= 3983 || p i

theorem every_spec (p : Nat → Bool) (h : every p = true) (i : Nat) (hi : i < 3983) :
    p i = true := by
  have hb := List.all_eq_true.mp h (i / 64) (List.mem_range.mpr (by omega))
  have hk := List.all_eq_true.mp hb (i % 64) (List.mem_range.mpr (by omega))
  have he : 64 * (i / 64) + i % 64 = i := by omega
  simpa [he, Nat.not_le.mpr hi] using hk

def peaks : List Nat := [3117, 3118, 3511]

def attest (i : Nat) : Bool :=
  checked depth i (table i) && depth i ≤ 21 && ((depth i == 21) == peaks.contains i)

/-- Separate certificates keep the peak memory of kernel reduction bounded. -/
private def blockOK (b : Nat) : Bool :=
  (List.range 64).all fun k =>
    let i := 64 * b + k
    i >= 3983 || attest i

private theorem checked0 : blockOK 0 = true := by decide +kernel
private theorem checked1 : blockOK 1 = true := by decide +kernel
private theorem checked2 : blockOK 2 = true := by decide +kernel
private theorem checked3 : blockOK 3 = true := by decide +kernel
private theorem checked4 : blockOK 4 = true := by decide +kernel
private theorem checked5 : blockOK 5 = true := by decide +kernel
private theorem checked6 : blockOK 6 = true := by decide +kernel
private theorem checked7 : blockOK 7 = true := by decide +kernel
private theorem checked8 : blockOK 8 = true := by decide +kernel
private theorem checked9 : blockOK 9 = true := by decide +kernel
private theorem checked10 : blockOK 10 = true := by decide +kernel
private theorem checked11 : blockOK 11 = true := by decide +kernel
private theorem checked12 : blockOK 12 = true := by decide +kernel
private theorem checked13 : blockOK 13 = true := by decide +kernel
private theorem checked14 : blockOK 14 = true := by decide +kernel
private theorem checked15 : blockOK 15 = true := by decide +kernel
private theorem checked16 : blockOK 16 = true := by decide +kernel
private theorem checked17 : blockOK 17 = true := by decide +kernel
private theorem checked18 : blockOK 18 = true := by decide +kernel
private theorem checked19 : blockOK 19 = true := by decide +kernel
private theorem checked20 : blockOK 20 = true := by decide +kernel
private theorem checked21 : blockOK 21 = true := by decide +kernel
private theorem checked22 : blockOK 22 = true := by decide +kernel
private theorem checked23 : blockOK 23 = true := by decide +kernel
private theorem checked24 : blockOK 24 = true := by decide +kernel
private theorem checked25 : blockOK 25 = true := by decide +kernel
private theorem checked26 : blockOK 26 = true := by decide +kernel
private theorem checked27 : blockOK 27 = true := by decide +kernel
private theorem checked28 : blockOK 28 = true := by decide +kernel
private theorem checked29 : blockOK 29 = true := by decide +kernel
private theorem checked30 : blockOK 30 = true := by decide +kernel
private theorem checked31 : blockOK 31 = true := by decide +kernel
private theorem checked32 : blockOK 32 = true := by decide +kernel
private theorem checked33 : blockOK 33 = true := by decide +kernel
private theorem checked34 : blockOK 34 = true := by decide +kernel
private theorem checked35 : blockOK 35 = true := by decide +kernel
private theorem checked36 : blockOK 36 = true := by decide +kernel
private theorem checked37 : blockOK 37 = true := by decide +kernel
private theorem checked38 : blockOK 38 = true := by decide +kernel
private theorem checked39 : blockOK 39 = true := by decide +kernel
private theorem checked40 : blockOK 40 = true := by decide +kernel
private theorem checked41 : blockOK 41 = true := by decide +kernel
private theorem checked42 : blockOK 42 = true := by decide +kernel
private theorem checked43 : blockOK 43 = true := by decide +kernel
private theorem checked44 : blockOK 44 = true := by decide +kernel
private theorem checked45 : blockOK 45 = true := by decide +kernel
private theorem checked46 : blockOK 46 = true := by decide +kernel
private theorem checked47 : blockOK 47 = true := by decide +kernel
private theorem checked48 : blockOK 48 = true := by decide +kernel
private theorem checked49 : blockOK 49 = true := by decide +kernel
private theorem checked50 : blockOK 50 = true := by decide +kernel
private theorem checked51 : blockOK 51 = true := by decide +kernel
private theorem checked52 : blockOK 52 = true := by decide +kernel
private theorem checked53 : blockOK 53 = true := by decide +kernel
private theorem checked54 : blockOK 54 = true := by decide +kernel
private theorem checked55 : blockOK 55 = true := by decide +kernel
private theorem checked56 : blockOK 56 = true := by decide +kernel
private theorem checked57 : blockOK 57 = true := by decide +kernel
private theorem checked58 : blockOK 58 = true := by decide +kernel
private theorem checked59 : blockOK 59 = true := by decide +kernel
private theorem checked60 : blockOK 60 = true := by decide +kernel
private theorem checked61 : blockOK 61 = true := by decide +kernel
private theorem checked62 : blockOK 62 = true := by decide +kernel

theorem audited : every attest = true := by
  change (List.range 63).all blockOK = true
  rw [show List.range 63 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62] from by decide]
  simp only [List.all_cons, List.all_nil, Bool.true_and,
    checked0, checked1, checked2, checked3, checked4, checked5, checked6,
    checked7, checked8, checked9, checked10, checked11, checked12, checked13,
    checked14, checked15, checked16, checked17, checked18, checked19, checked20,
    checked21, checked22, checked23, checked24, checked25, checked26, checked27,
    checked28, checked29, checked30, checked31, checked32, checked33, checked34,
    checked35, checked36, checked37, checked38, checked39, checked40, checked41,
    checked42, checked43, checked44, checked45, checked46, checked47, checked48,
    checked49, checked50, checked51, checked52, checked53, checked54, checked55,
    checked56, checked57, checked58, checked59, checked60, checked61, checked62]

end Panini.Inheritance
