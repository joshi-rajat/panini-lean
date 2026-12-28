import Panini.Table

/-!
The comparison target is a specific family of 41 sound classes. Numbering
follows W. Petersen, *Zur Minimalität von Pāṇinis Śivasūtras*, Fig. 2.7,
pp. 32–34 and Fig. 6.1. We use the two readings of aṆ separately, iṆ with
the later Ṇ, and omit the disputed #35 (*rĀ) whose marker is outside the
fourteen-row table. For ṅaM, bhaṢ and haŚ compare A.8.3.32, 8.2.37, 6.1.114.
The upper case in a transcription like śaL distinguishes the closing marker.

The traditional decoding defines the target *sets*. An alternative coding
may reassign all starts and endpoints and even permute the sounds.
-/

namespace Panini

abbrev Code := Sound × Nat

def inventory : List Code := [
  -- 1–8     aK aC aṬ aṆ₁ aṆ₆ aM aL aŚ
  (.a, 2), (.a, 4), (.a, 5), (.a, 1), (.a, 6), (.a, 7), (.a, 14), (.a, 10),
  -- 9–15    iK iC iṆ uK eṄ eC aiC
  (.i, 2), (.i, 4), (.i, 6), (.u, 2), (.e, 3), (.e, 4), (.ai, 4),
  -- 16–21   khaY khaR ṅaM caR chaV jaŚ
  (.kh, 12), (.kh, 13), (.«ṅ», 7), (.c, 13), (.ch, 11), (.j, 10),
  -- 22–26   jhaY jhaR jhaL jhaŚ jhaṢ
  (.jh, 12), (.jh, 13), (.jh, 14), (.jh, 10), (.jh, 9),
  -- 27–34   baŚ bhaṢ maY yaÑ yaṆ yaM yaY yaR
  (.b, 10), (.bh, 9), (.m, 12), (.y, 8), (.y, 6), (.y, 7), (.y, 12), (.y, 13),
  -- 36–42   raL vaL vaŚ śaR śaL haL haŚ
  (.r, 14), (.v, 14), (.v, 10), (.«ś», 13), (.«ś», 14), (.h, 14), (.h, 10)
]

abbrev denote (p : Code) (x : Sound) : Prop := x ∈ decode p.1 p.2

theorem aL_all (x : Sound) : denote (.a, 14) x := by
  have all : decode .a 14 = sounds := by decide
  change x ∈ decode .a 14
  exact all.symm ▸ mem_sounds x

theorem inventory_size : inventory.length = 41 := by decide
theorem inventory_nodup : inventory.Nodup := by decide
theorem inventory_valid :
    ∀ p ∈ inventory, rowEnd p.2 ∈ ends ∧ sounds.idxOf p.1 < rowEnd p.2 := by decide

end Panini
