import Panini.ScopeData

/-! Export source ordinals, preserving repetitions and the order of the fields. -/
open Panini.ScopeData

private def showIds (ns : List Nat) : String :=
  String.intercalate " " (ns.map toString)

def main : IO Unit := do
  let out ← IO.getStdout
  for i in [:3983] do
    let row := table i
    out.putStrLn s!"{i}\t{showIds row.carried}\t{showIds row.scope}\t{depth i}"
