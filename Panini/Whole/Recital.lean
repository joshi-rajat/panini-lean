import Panini.Certified.Technical
import Panini.Grammar.Phonemes
import Panini.Inventory

/-!
# Reading a class from the full recitation

The earlier list decoder removes markers first. Here the 43 sound
occurrences and the 14 marker occurrences occupy separate positions
in one series. Use the first occurrence of the opening sound and
the supplied closing row. The final h is a sound, not a marker.
Represent single phonemes, including aspirates, in SLP1.
-/

namespace Panini.Whole.Recital
open Certified Technical Batch Grammar

def mark : Marker → Char
  | .«Ṇ» => 'R' | .K => 'k' | .«Ṅ» => 'N' | .C => 'c'
  | .«Ṭ» => 'w' | .M => 'm' | .«Ñ» => 'Y' | .«Ṣ» => 'z'
  | .«Ś» => 'S' | .V => 'v' | .Y => 'y' | .R => 'r' | .L => 'l'

def unit (x : Sound) : B004.Citation := [.said (B165.letter x)]

theorem injective {x z : Sound} (h : unit x = unit z) : x = z := by
  have e : B165.letter x = B165.letter z := by simpa [unit] using h
  have a := (Phonemes.readSound_iff _ x).mpr e
  have b := (Phonemes.readSound_iff _ z).mpr rfl
  exact Option.some.inj (a.symm.trans b)

def tape : List Entry :=
  rows.flatMap fun r => (r.body.map fun x => Entry.item (unit x)) ++ [.delimiter (mark r.marker)]

def start (p : Code) := tape.idxOf (.item (unit p.1))
def last (p : Code) := rowEnd p.2 + (p.2 - 1)
def closing (p : Code) := mark (rows[p.2 - 1]?.map Row.marker |>.getD .L)

def query (p : Code) (c : Char) (x : Sound) : Technical.Range :=
  ⟨tape,start p,last p,unit p.1,c,unit x⟩

def body (p : Code) := ((tape.take (last p + 1)).drop (start p)).filterMap payload

set_option maxHeartbeats 4000000 in
theorem windows :
    ∀ p ∈ inventory,
      tape[start p]? = some (.item (unit p.1)) ∧
      tape[last p]? = some (.delimiter (closing p)) ∧
      body p = (decode p.1 p.2).map unit := by decide +kernel

theorem literal {p : Code} (h : p ∈ inventory) (c : Char) (x : Sound) :
    rangeRun (query p c x) = true ↔ c = closing p ∧ denote p x := by
  obtain ⟨a,b,d⟩ := windows p h
  change (_ && _ && (body p).contains (unit x)) = true ↔ _
  simp only [Bool.and_eq_true,List.contains_iff_mem,d,List.mem_map,beq_iff_eq]
  simp only [query,a,b,Option.bind_some,stop,Option.some.injEq,true_and]
  change (some (closing p) = some c ∧ _) ↔ _
  rw [Option.some.injEq]
  exact and_congr eq_comm
    ⟨fun ⟨z,m,e⟩ => injective e ▸ m,fun m => ⟨x,m,rfl⟩⟩

-- connects: Panini.Certified.Technical | Panini.Grammar.Phonemes | exact | For all 41 classes compare the independent position and marker prescription with membership after the markers have been removed.
theorem exact {p : Code} (h : p ∈ inventory) (c : Char) (x : Sound) :
    rangeSpec (query p c x) ↔ c = closing p ∧ denote p x :=
  (exactRange.iff_spec _).symm.trans (literal h c x)

end Panini.Whole.Recital
