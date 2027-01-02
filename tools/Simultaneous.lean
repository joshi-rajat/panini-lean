import Panini.Whole.DeclJointOrders
import Panini.Whole.DeclCoupled

/-! Export solutions on directed support graphs. The companion Python
test computes each set independently by testing all eight assignments. -/

open Panini Panini.Whole

private def name : DeclOrders.Grant → String
  | .instrument => "I"
  | .locus => "L"
  | .desired => "D"
  | .incidental => "U"

private def graph (m : Nat) : DeclGround.Facts :=
  {DeclCycle.ring true with
    goals := fun a i => if a == 0 && (i == 1 || i == 3) then 1 else 0
    effects := [(2,42)]
    efficacy := fun i => if i == 3 then 1 else 0
    locations := ((List.range 9).filter (m.testBit ·)).map fun i => (i / 3 + 1,i % 3 + 1)}

private def encode (xs : List Nat) : String :=
  if xs.isEmpty then "-" else String.join (xs.map toString)

private def exportRows : IO Unit := do
  for x in DeclOrders.ranks do
    let label := String.join (x.val.map name)
    let bs := String.join ((DeclJointOrders.suite x).map fun b => if b then "1" else "0")
    for m in [0:512] do
      let xs := DeclEquilibria.solve x (graph m) 0 3
      IO.println s!"{label}\t{bs}\t{m}\t{String.intercalate "," (xs.map encode)}"

def main (args : List String) : IO Unit := do
  if args.contains "--check-all" then
    exportRows
    return
  IO.println "Each word separately can be either an object or a location."
  for w in DeclCoupled.forms do
    let n := (DeclJoint.read DeclCoupled.high 2 DeclCoupled.pair w).length
    IO.println s!"{w}   {n} joint reading(s)"
  for r in [DeclCoupled.pair,DeclCoupled.odd] do
    let n := (DeclJoint.read DeclCoupled.high 2 r DeclCoupled.alone).length
    IO.println s!"{DeclCoupled.alone} with {r.facts.locations.length} support edges   {n} reading(s)"
