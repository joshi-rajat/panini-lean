import Panini.Reduction

/-! Export the edges of the checked minimum navigation index. -/
open Panini.Reduction

def main : IO Unit := do
  let out ← IO.getStdout
  for i in [:3983] do
    let refs := String.intercalate " " ((kept i).map toString)
    out.putStrLn s!"{i}\t{refs}"
