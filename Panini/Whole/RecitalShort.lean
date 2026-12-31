import Panini.Whole.RecitalBudget

/-!
# Attaining 56 positions for queries with family expansion

Remove the one vocalic ḷ from the sound sequence. Shift every cut
after it one place left. We check whole lists for every source code.
The keys for the 41 lookups and the conventional rule allowing joint
treatment are retained as side information, outside the slot cost.
This shorter list would fail as a literal recitation.
-/

namespace Panini.Whole.Recital

def short := sounds.erase Sound.«ḷ»

def moveCut (n : Nat) := if n < 5 then n else n - 1
def cuts := ends.map moveCut

def removeLiquid (l : List Sound) := l.filter fun x => x != .«ḷ»

set_option maxHeartbeats 2000000 in
theorem computed :
    ∀ p ∈ inventory,
      (((short.map rep).take (moveCut (rowEnd p.2))).drop (short.idxOf p.1)) =
        removeLiquid (decode p.1 p.2) := by decide +kernel

theorem works : Faithful short cuts := by
  apply (windows_iff ..).mpr
  intro p h
  refine ⟨short.idxOf p.1,_,List.mem_map.mpr ⟨_,(inventory_valid p h).1,rfl⟩,?_⟩
  intro x ne
  simp [computed p h,removeLiquid,ne,denote]

theorem missing : ¬ Represents short cuts := by
  intro h
  exact (by decide : Sound.«ḷ» ∉ short) (covers_sounds h.realizes .«ḷ»)

-- connects: Panini.Whole.RecitalBudget | Panini.Minimum | optimum | An actual 42 plus 14 table for family-expanded queries reaches the lower bound and fails the literal specification.
theorem optimum :
    Faithful short cuts ∧ ¬ Represents short cuts ∧
    short.length = 42 ∧ cuts.length = 14 ∧
    ∀ xs ms, Faithful xs ms →
      42 ≤ xs.length ∧ 56 ≤ xs.length + ms.length ∧
      (xs.length = 42 → 14 ≤ ms.length) := by
  refine ⟨works,missing,by decide,by decide,fun xs ms ok => ?_⟩
  obtain ⟨a,b⟩ := lower ok
  exact ⟨a,b,by omega⟩

end Panini.Whole.Recital
