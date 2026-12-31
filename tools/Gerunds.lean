import Panini.Whole.GroupRuns

open Panini.Whole Group Bhuj

private def inputs : Nat → List (List Act)
  | 0 => [[]]
  | n+1 => (inputs n).flatMap fun l => [.eat :: l,.drink :: l]

private def formatPart (p : Part) :=
  let label := if p.act == .eat then "eat" else "drink"
  if p.extra = 0 then label else label ++ " twice"

private def inspectAt (w : String) (i : Nat) : IO Unit := do
  let some ps := Group.get w i | throw <| IO.userError "No grouping at this rank."
  let r := timing ps
  let some cs := Bhuj.read r w | throw <| IO.userError "Replay failed."
  unless cs == List.replicate ps.length Choice.gerund && render r.blocks cs == w do
    throw <| IO.userError "Unexpected suffix choice."
  IO.println s!"{i}  {String.intercalate " | " (ps.map formatPart)}"

private def checkAll : IO Unit := do
  let mut tested := 0
  let mut readings := 0
  for n in [:7] do
    for l in inputs n do
      let w := heardText l
      let ws := recover w
      tested := tested + 1
      unless ws.length == amount w && ws == Group.split l && ws == ws.eraseDups &&
          (Group.get w ws.length).isNone do
        throw <| IO.userError s!"Index count mismatch at {w}."
      for (p,i) in ws.zipIdx do
        readings := readings + 1
        unless Group.get w i == some p && flatten p == l do
          throw <| IO.userError s!"Wrong grouping {i} at {w}."
        let some r := request w i | throw <| IO.userError "No replay."
        let cs := List.replicate p.length Choice.gerund
        unless Bhuj.read r w == some cs && render r.blocks cs == w do
          throw <| IO.userError s!"Invalid witness at rank {i} of {w}."
  for w in ["","vrajanti","bhojaṃbhojaṃvrajati","bhuktvā","pītvā v rajati",
       "bhuktvābhuktvāvrajatii","bhukvābhuktvāvrajati"] do
    unless amount w == 0 && (Group.get w 0).isNone do throw <| IO.userError s!"Accepted {w}."
  let w := heardText (List.replicate 100 .eat)
  let k := 573147844013817084101
  let last := List.replicate 50 (Part.mk .eat 1)
  unless tested == 127 && readings == 517 && amount w == k && Group.get w (k-1) == some last &&
      (Group.get w k).isNone && Bhuj.read (timing last) w == some (List.replicate 50 .gerund) do
    throw <| IO.userError s!"Unexpected totals {tested} and {readings} or large index failure."
  IO.println s!"Gerunds replayed {readings} groupings over {tested} texts and the last of {k} groupings for 100 identical episodes."

def main (args : List String) : IO Unit := do
  let args := args.filter (· != "--")
  match args with
  | ["--check-all"] => checkAll
  | [w,n] =>
    let some i := n.toNat? | throw <| IO.userError "Use a nonnegative rank starting at 0."
    IO.println s!"{amount w} groupings under the one-gerund-per-episode reading"
    inspectAt w i
  | _ =>
    let w := args.headD "bhuktvābhuktvābhuktvāpītvāpītvāvrajati"
    IO.println s!"{w}  {amount w} groupings under the one-gerund-per-episode reading"
    for i in [:min (amount w) 12] do inspectAt w i
