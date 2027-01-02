import Panini.Whole.DeclHeardRelay

/-! Compare audible contours, accent histories and grammatical reports.
The second and third counts need not be the same. -/

open Panini.Whole
open DeclPitchActor (score high low surviving)
open DeclHeardRelay (vote again)
open DeclRelay (q)

private def test (b : Bool) (bs : List Bool) (exhaustive : Bool) : IO Unit := do
  let a := vote b
  let rest := again bs
  let count := (b :: bs).count false
  let r := DeclHeard.build q true a rest
  unless r.1 == 2^count && (r.2 r.1).isNone do throw (IO.userError "Wrong report count")
  if exhaustive then
    let plain := DeclChain.read q true a.scene (rest.map (·.scene))
    let filtered := plain.filter fun t =>
      let actors := (DeclPitchReport.parts t).map Prod.fst
      let picks := actors.filter (· != 9)
      picks.length == bs.length + 1 &&
        (picks.zip (b :: bs)).all fun (i,k) => if k then i == 8 else i == 7 || i == 8
    unless filtered.length == r.1 do throw (IO.userError "Mismatch in direct filter")
    for i in [0:r.1] do
      unless r.2 i == filtered[i]? do throw (IO.userError s!"Wrong reading at {i}")
  let some last := r.2 (r.1-1) | throw (IO.userError "Missing final reading")
  let actors := (DeclPitchReport.parts last).map Prod.fst
  unless actors == 8 :: (bs.flatMap fun _ => [9,8]) do
    throw (IO.userError "Wrong actors in final reading")
  let w : DeclPitchReport.Sheet :=
    ⟨q,(a.score,a.scene),rest.map (fun p => (p.score,p.scene))⟩
  let block := DeclPitchReport.block w last
  unless block.1 == 2^(2*bs.length+1) && (block.2 block.1).isNone do
    throw (IO.userError "Wrong number of accent histories")
  for i in [0,block.1/2,block.1-1] do
    let some path := block.2 i | throw (IO.userError s!"Missing pitch history at {i}")
    unless path.length == actors.length && path.all (fun p => p.2 == if p.1 then high else low) do
      throw (IO.userError "Inconsistent retention decision")
    if bs.length ≤ 1 then
      let j := 2^(bs.length+1)-1
      unless DeclPitchReport.get (DeclPitchReport.catalog true) w j i == some (last,path) do
        throw (IO.userError "Combined index disagrees")
  if !exhaustive then
    let noun := if r.1 == 1 then "report" else "reports"
    IO.println s!"{2*bs.length+3} clauses, {count} free choices, {r.1} grammatical {noun}."
    IO.println s!"Before filtering by observed pitch, the last report permits {block.1} pitch histories."

def main (args : List String) : IO Unit := do
  if args.contains "--check-all" then
    for n in [0:3] do
      for k in [0:2^(n+1)] do
        test (k.testBit n) ((List.range n).map k.testBit) true
    test true (List.replicate 64 true) false
  else
    IO.println "The pairs give the person seen and the actor of the next event."
    for word in ["ca","aha","vā"] do
      IO.println s!"{word} understood. Low {repr (surviving (score word 7) low)}, high {repr (surviving (score word 7) high)}"
    test false [false,false] false
    test true [true,true] false
