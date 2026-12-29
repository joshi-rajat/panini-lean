import Panini.Script
import Panini.TextData

/-! Read the pinned text with the reversible tokenization. -/
open Panini.Nagari
open Panini.TextData

def fields (s : String) : IO String := do
  let some seq := Panini.Script.read s | throw (IO.userError s!"Unrecognized spelling {s}")
  unless Panini.Script.write seq = s do throw (IO.userError "Rendering mismatch")
  let xs := seq.flatten
  let split := seq.map fun seg => String.intercalate " " (seg.map fun x =>
    if x = .mark .space then "·" else roman x)
  return s!"{s}\t{display xs}\t{String.intercalate " | " split}\t{xs.length}"

def main (args : List String) : IO Unit := do
  match args.filter (· != "--") with
  | [] =>
    let mut n := 0
    for line in (← IO.FS.lines "tools/sutras.tsv") do
      let [ref,w] := line.splitOn "\t" | throw (IO.userError "Invalid text row")
      unless word (label n) = w do throw (IO.userError s!"Dictionary mismatch at {ref}")
      unless row (first (label n) + slot n) = n do throw (IO.userError s!"Index mismatch at {ref}")
      IO.println (ref ++ "\t" ++ (← fields w) ++ s!"\t{label n}\t{slot n}")
      n := n+1
    unless n = 3983 do throw (IO.userError "Wrong edition size")
  | words =>
    for w in words do IO.println (← fields w)
