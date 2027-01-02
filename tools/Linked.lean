import Panini.Whole.DeclRelay

/-! Retrieve whole interpretations of a sequence with exponentially
many choices. The bit check uses only the known order of the two
possible referents in this example. -/
open Panini.Whole
open DeclRelay (q forward backward again)

private def checkAt (b : DeclChainIndex.Block DeclChain.Report) (n k : Nat) : IO Unit := do
  let some ((patient,t,a,xs),zs) := b.2 k | throw (IO.userError s!"No report at {k}")
  let bits := (List.range (n+1)).reverse.map fun j => if k.testBit j then 8 else 7
  unless t.agent == 4 && t.episodes.contains 2 && patient.id == bits.head! do
    throw (IO.userError s!"Earlier evidence failed at {k}")
  let pairs := ((a,xs) :: zs).map fun z =>
    (z.1,z.2.map fun m => m.focus.id)
  let expected := (bits.flatMap fun i => [(9,[9,i]),(i,[i,9])]).drop 1
  unless pairs == expected do throw (IO.userError s!"Contact chain failed at {k}")
  for z in (a,xs) :: zs do
    unless z.2.map (·.role) == [.agent,.object] do
      throw (IO.userError "Wrong role sequence")

private def run (n : Nat) : IO Unit := do
  let b := DeclChainIndex.build q true forward (again n)
  let size := 2^(n+1)
  unless b.1 == size && (b.2 size).isNone && (b.2 (size+1)).isNone do
    throw (IO.userError "Incorrect count or out-of-range result")
  if n ≤ 3 then
    let direct := DeclChain.read q true forward (again n)
    unless direct.length == b.1 do throw (IO.userError "Wrong direct length")
    for i in [0:size] do
      unless b.2 i == direct[i]? do throw (IO.userError s!"Different reports at {i}")
      checkAt b n i
  else
    for i in [0,1,size/3,size/2,size-2,size-1] do checkAt b n i
  IO.println s!"{2*n+3} clauses, {size} distinct reports."

def main (args : List String) : IO Unit := do
  if args.contains "--check-all" then
    for n in [0,1,2,3,64] do run n
    let incompatible := {backward with roster := {backward.roster with
      pop := fun i => if i == 9 then 2 else 1}}
    unless (DeclChainIndex.build q true forward [forward]).1 == 0 &&
        (DeclChainIndex.build q true forward [incompatible]).1 == 0 &&
        (DeclChainIndex.build q false forward [backward]).1 == 0 do
      throw (IO.userError "Invalid successor accepted")
  else
    IO.println "The person seen must be named first in the next clause."
    IO.println s!"  {forward.text}"
    IO.println s!"  {backward.text}"
    IO.println "Two participants share the first name. Each new pair of clauses doubles the choices."
    for n in [0,1,2,3,10] do run n
