import Panini.ReadingContrast

/-! Four views in the offline reader, evaluated by the two Lean programs
compared in disagreement_iff. The example fixes the preverb, root, gender
and role. The proof itself quantifies over all frames. -/
open Panini.Certified.InstrumentNames Panini.ReadingContrast

def main : IO Unit := do
  for river in [false, true] do
    for name in [false, true] do
      let frame := exampleFrame "ava" "tṝ" .locus (if river then .riverFord else .other) name
      IO.println s!"{river}\t{name}\t{strict frame}\t{extended frame false}"
