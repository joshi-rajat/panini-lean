import Panini.Catalog

/-! Export one headerless TSV row per citation, with one-based ordinal,
reference, batch number and position within the batch. -/

open Panini.Catalog

def main : IO Unit := do
  let out ← IO.getStdout
  for r in refs do
    let i := ordinal r
    let b := batchOf i
    out.putStrLn s!"{i + 1}\t{r.a}.{r.p}.{r.n}\t{b + 1}\t{i - batchStart b + 1}"
