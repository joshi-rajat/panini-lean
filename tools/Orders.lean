import Panini.Whole.ParticleSamples

/-! Direct access to a synthetic sequence of optional adhi occurrences. -/

open Panini.Whole.Stack
open Panini.Batch.B017 (Register)

private def compareAll : IO Unit := do
  let mut checked := 0
  for n in [:9] do
    for r in [Register.ordinary,.vedic] do
      for b in [true,false] do
        let xs := series n
        let rows := solve r action b xs
        let index := build r action b xs
        unless rows.length == count r action b xs && rows.length == index.size do
          throw (IO.userError "Enumeration and count disagree")
        for i in [:rows.length+1] do
          unless index.get i == rows[i]? do
            throw (IO.userError s!"Lookup mismatch at index {i}, length {n}")
          checked := checked + 1
  let large := build .vedic action true (series 80)
  unless large.size == 2^80 && large.get (2^80-2) == some (List.replicate 79 false ++ [true])
      && large.get (2^80) == none do
    throw (IO.userError "Large lookup failed")
  IO.println s!"Compared {checked} lookups with enumeration and tested the index for 2^80 readings."

private def showIndex (n i : Nat) : IO Unit := do
  IO.println s!"Synthetic test with {n} optional adhi occurrences before kṛñ."
  IO.println "Indexing starts at zero. From nearest to farthest, V means verbal and K means karmapravacanīya."
  for (label,r) in [("Ordinary",Register.ordinary),("Vedic",Register.vedic)] do
    let index := build r action true (series n)
    IO.println s!"{label}   {index.size} readings"
    match index.get i with
    | some row =>
        let out := String.mk (row.map fun bit => if bit then 'V' else 'K')
        IO.println s!"  {i}   {out}"
    | none => IO.println s!"  {i}   out of range"

def main (args : List String) : IO Unit := do
  match args.filter (· != "--") with
  | ["--check-all"] => compareAll
  | [] => showIndex 5 3
  | [n,i] =>
    match n.toNat?,i.toNat? with
    | some k,some j => showIndex k j
    | _,_ => throw (IO.userError "Supply a natural length and zero-based index")
  | _ => throw (IO.userError "Use two numbers or --check-all")
