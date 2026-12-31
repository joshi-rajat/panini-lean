import Panini.Whole.CompoundCells
import Panini.Whole.Probes

/-!
Show the two possible full groupings in the semantic test and compare
the parser that explores all structures with the one using the supplied
readings. Then inflect the structures of a separate three-word test.
-/

open Panini.Whole.Nested Example

private def display : Tree → String
  | .leaf t => t.stem
  | .node a b => "(" ++ display a ++ " " ++ display b ++ ")"

private def check (name : String) (u : Context) (xs : List Token)
    (expected : Nat) (quiet : Bool) : IO Unit := do
  let trees := fast u xs
  let found := compounds u xs
  unless trees.length == expected && decide (trees.Perm found) do
    throw (IO.userError s!"Searches disagree or unexpected count in {name}")
  unless quiet do IO.println s!"{name} · {trees.length} full groupings"
  for t in trees do
    unless verify u xs [t] do throw (IO.userError s!"Rejected grouping in {name}")
    unless quiet do IO.println s!"  {display t}"
  for (tr,fs) in run u xs do
    unless verify u xs fs && tr.length + fs.length == 2 * xs.length + 1 do
      throw (IO.userError s!"Bad history in {name}")

private def caseName : Panini.Batch.B063.Case → String
  | .nom => "nominative"
  | .acc => "accusative"
  | .instr => "instrumental"
  | .dat => "dative"
  | .abl => "ablative"
  | .gen => "genitive"
  | .loc => "locative"

private def numberName : Panini.Batch.B063.Count → String
  | .sg => "singular"
  | .du => "dual"
  | .pl => "plural"

open Panini.Whole.CompoundText in
private def inflected (quiet : Bool) : IO Unit := do
  let mut total := 0
  for (c,n) in Demo.cells do
    let i := Demo.sample c n
    for ((t,h),w) in shared false i do
      total := total + 1
      unless Panini.Whole.CompoundText.check false i t h w &&
          (Demo.answers w).contains (t,(c,n),w) do
        throw (IO.userError s!"Bad inflected path for {w}")
  unless total == 44 do throw (IO.userError s!"Expected 44 paths, got {total}")
  if quiet then
    IO.println "Replayed all 44 compound paths in the 21-cell test."
  else
    IO.println "Separate inflection test with deva, loka and gaja"
    for w in ["devalokagajaḥ","devalokagajābhyām"] do
      let rows := Demo.answers w
      IO.println s!"{w} · {rows.length} readings"
      for (t,(c,n),_) in rows do
        IO.println s!"  {display t}  {caseName c} {numberName n}"

def main (args : List String) : IO Unit := do
  let quiet := args.contains "--check-all"
  unless quiet do IO.println "Test inputs for three nominal entries. Parentheses give structure only."
  check "Two complete meanings" ambiguous input 2 quiet
  check "Only the connection through the man" narrowed input 1 quiet
  check "Only the direct connection to the house" (exampleWith [star]) input 1 quiet
  check "Same meaning listed twice" repeated input 1 quiet
  check "Missing inner reading" missing input 0 quiet
  check "Facts split between readings" splitMeaning input 0 quiet
  check "One reading with both incompatible links" inconsistent input 0 quiet
  check "Different semantic units" ambiguous differentUnit 0 quiet
  check "Duplicate occurrence number" ambiguous [king,king] 0 quiet
  if quiet then IO.println "Checked exhaustive and meaning-based search on nine structural inputs."
  inflected quiet
