import Panini.Whole.DemoBank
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

open Panini.Whole.CompoundText in
private def verifyWords : IO Unit := do
  let ws := (Demo.inventory.map fun z => z.2.2).eraseDups
  let mut total := 0
  for (r,ns,extended) in [(Demo.baseline,[Panini.Batch.B063.Count.sg],false),
      (Demo.small,Demo.numbers,false),(Demo.large,Demo.numbers,true)] do
    for w in ws do
      let found := parse r w
      let expected := Demo.reference ns extended w
      unless found == expected do
        throw (IO.userError s!"Mismatch for {w} in the word-boundary test")
      total := total + found.length
    for w in ["","devaḥ","gajalokadevaḥ","devalokagaja","devalokagajātā"] do
      unless (parse r w).isEmpty do throw (IO.userError s!"Unexpected parse of {w}")
  unless total == 968 do throw (IO.userError s!"Expected 968 test rows, got {total}")
  IO.println "Compared 968 returned rows on 17 spellings across three vocabularies. Rejected five controls per vocabulary."

open Panini.Whole.CompoundText in
private def inspectWord (w : String) : IO Unit := do
  let result := parse Demo.large w
  let keys := (result.map fun z => (forget z.1,z.2)).eraseDups
  IO.println s!"{w} · {result.length} readings in the expanded test vocabulary"
  for (t,_,c,n) in keys do
    let choices := product Demo.large.bank t.front
    IO.println s!"  {display t}  {caseName c} {numberName n}  × {choices}"

def main (args : List String) : IO Unit := do
  if args.contains "--analyze" then
    let ws := args.filter (fun w => w != "--" && w != "--analyze")
    for w in (if ws.isEmpty then [Panini.Whole.CompoundText.Demo.dual] else ws) do
      inspectWord w
    return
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
  if quiet then verifyWords
