import Panini.Whole.DeclDelay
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

private def late (n : Nat) : IO Unit := do
  let before := DeclDelay.pairs n
  let measure := DeclChainIndex.build DeclRiverScope.later
  let size := 2^(n+1)
  for line in [DeclDelay.ordinary, DeclDelay.last] do
    let ss := before ++ [line]
    let broad := measure true DeclDelay.first ss
    let strict := measure false DeclDelay.first ss
    let changes := line.text == DeclDelay.last.text
    unless broad.1 == size && strict.1 == (if changes then 0 else size) do
      throw (IO.userError "Unexpected lexical contrast")
    for i in [0,size/2,size-1] do
      let some r := broad.2 i | throw (IO.userError "Missing broad report")
      let names := DeclChainRiver.entries r
      unless names.length == 2*(ss.length+1) &&
          names.contains (DeclOrigins.noun "avatāra") == changes &&
          strict.2 i == (if changes then none else some r) do
        throw (IO.userError s!"Wrong lexical evidence at position {i}")
  IO.println s!"{2*n+4} clauses. Changing only the final name removes all {size} strict reports."

def main (args : List String) : IO Unit := do
  if args.contains "--check-all" then
    for n in [0,1,2,3,64] do run n
    for n in [0,3,64] do late n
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
