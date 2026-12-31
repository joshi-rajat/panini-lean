import Panini.Whole.Probes

/-!
Show the two possible full groupings in the semantic test and compare
the parser that explores all structures with the one using the supplied
readings. No spellings are derived here.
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
