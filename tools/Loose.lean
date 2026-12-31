import Panini.Whole.LooseReplay

open Panini.Whole Bhuj Loose

private def options (t : Nat) :=
  [prior .eat t false,prior .drink t false,prior .eat t true,prior .drink t true]

private def casesToCheck : List (List Block) :=
  [[]] ++ (options 0).map (fun b => [b]) ++
    ((options 0).flatMap fun b => (options 2).map fun c => [b,c])

private def checkReplay (w : String) (n : Nat) : IO Unit := do
  let some r := replay w n | throw <| IO.userError s!"No request for {w} with {n} episodes."
  let some cs := Bhuj.read r w | throw <| IO.userError s!"No reading at {n}."
  unless (Group.heard r.blocks).length == n && render r.blocks cs == w do
    throw <| IO.userError "Incorrect length or surface."

private def checkAll : IO Unit := do
  let mut total := 0
  let mut expanded := 0
  for bs in casesToCheck do
    for (cs,w) in Bhuj.run ⟨journey 4,bs⟩ do
      let n := (Group.heard bs).length
      let short := fast w
      unless (plans w).contains (outline bs,cs) && short == answer w &&
          short.contains n && (!short.contains (n+1) || short.contains (n+7)) do
        throw <| IO.userError s!"Lost a witness for {w}."
      total := total + 1
      if n > 0 && (replay w (n-1)).isSome then throw <| IO.userError "Allowed an undersized input."
      if short.contains (n+1) then
        expanded := expanded + 1
        checkReplay w (n+7)
      else checkReplay w n
      unless fast (w ++ "i") == .empty do throw <| IO.userError "Accepted a modified verb."
  for w in ["","vrajat","bhuktvāmvrajati","bhojaṃvrajati","bhojaṃpāyaṃvrajati",
    "bhojamvrajati","pāyampāyamvrajati","bhuktvāpāyaṃvrajati","pāyaṃpāyavrajati"] do
    unless fast w == .empty && (plans w).isEmpty do throw <| IO.userError s!"Accepted {w}."
  let w := String.join (List.replicate 100 "bhuktvā") ++ "vrajati"
  unless fast w == .fromN 100 && fast "pītvābhuktvāvrajati" == .single 2 &&
      fast "vrajati" == .single 0 && total == 157 do
    throw <| IO.userError s!"Unexpected range or size {total}."
  checkReplay w 1000
  checkReplay "pāyaṃpāyaṃvrajati" 1000
  IO.println s!"Loose checked {total} analyses, {expanded} admitting extra episodes. Built both thousand-episode inputs."

private def showRange (w : String) : IO Unit := do
  let result := match fast w with
    | .empty => "outside this grammar"
    | .single n => s!"exactly {n}"
    | .fromN n => s!"any number from {n} upward"
  IO.println s!"{w}  {result}"

def main (args : List String) : IO Unit := do
  let args := args.filter (· != "--")
  match args with
  | ["--check-all"] => checkAll
  | [w,k] =>
    let some n := k.toNat? | throw <| IO.userError "Use a nonnegative number of episodes."
    showRange w
    if (fast w).contains n then
      checkReplay w n
      let sizes := (assignment w n).map fun p => p.extra + 1
      IO.println s!"Replayed {n} episodes with group sizes {sizes}."
    else IO.println s!"No reading with {n} episodes."
  | [w] => showRange w
  | _ =>
    for w in ["vrajati","bhuktvāpītvāvrajati","bhuktvābhuktvāvrajati",
      "bhojaṃbhojaṃvrajati","pāyaṃvrajati"] do showRange w
