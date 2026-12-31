import Panini.Whole.TripReplay

open Panini.Whole Trip

private def options (t : Nat) :=
  [Bhuj.prior .eat t false,Bhuj.prior .drink t false,
   Bhuj.prior .eat t true,Bhuj.prior .drink t true]

private def inputs : List (List Bhuj.Block) :=
  [[]] ++ (options 1).map (fun b => [b]) ++
    ((options 1).flatMap fun b => (options 3).map fun c => [b,c])

private def reconstruct (w : String) (v : Bool) (n : Nat) : IO Unit := do
  let some x := replay w v n | throw <| IO.userError s!"No replay for {w} at {n}."
  unless x.lead.vedic == v && (Group.heard x.blocks).length == n &&
      (Trip.read x w).isSome do
    throw <| IO.userError s!"Replay does not read back for {w} at {n}."

private def checkAll : IO Unit := do
  let mut tested := 0
  let mut moved := 0
  let mut rejected := 0
  for i in [Gomati.Item.cow,.tree,.barley] do
    for v in [false,true] do
      for bs in inputs do
        let x : Request := ⟨subject i v 4,bs⟩
        let rows := Trip.run x
        let n := (Group.heard bs).length
        unless rows.length == factor x * 5 ^ Bhuj.repetitions bs &&
            (rows.map Prod.snd).eraseDups.length == rows.length do
          throw <| IO.userError "Missing or duplicate spelling."
        for (t,w) in rows do
          unless Trip.read x w == some t && (range w false).contains n == (t.1 == .lyap) &&
              range (w ++ "i") v == .empty do
            throw <| IO.userError s!"Bad register, trace or boundary for {w}."
          reconstruct w v n
          if (range w v).contains (n+3) then
            reconstruct w v (n+3)
            moved := moved + 1
          if n > 0 && (replay w v (n-1)).isSome then
            throw <| IO.userError "A spelling lost an obligatory episode."
          tested := tested + 1
        let bad := Bhuj.prior .eat 0 false
        for b in [{bad with head := {bad.head with who := 8}},Bhuj.prior .drink 5 false] do
          unless (Trip.run {x with blocks := bs ++ [b]}).isEmpty do
            throw <| IO.userError "A final block changed the agent or exceeded the deadline."
          rejected := rejected + 1
  unless tested == 1413 && rejected == 252 do throw <| IO.userError "Wrong test scope."
  reconstruct "gomatī prakṛtya bhuktvābhuktvāvrajati" false 1000
  for w in ["gomatī prakṛtya ","yavavatī prakṛtya vrajati","prakṛtya vrajati",
      "gomatī prakṛtya vrajati vrajati","gomatī prakṛtya bhojaṃvrajati"] do
    unless range w true == .empty do throw <| IO.userError s!"Unexpected reading of {w}."
  IO.println s!"Trip replayed {tested} sentences, {moved} with extra episodes, and one at 1000. Rejected {rejected} altered final blocks."

private def report (w : String) : IO Unit := do
  IO.println w
  for v in [false,true] do
    let name := if v then "Vedic" else "Ordinary"
    match range w v with
    | .empty => IO.println s!"  {name}   no reading"
    | .single n => IO.println s!"  {name}   exactly {n} eating or drinking episodes"
    | .fromN n => IO.println s!"  {name}   any number of eating or drinking episodes from {n} up"

def main (args : List String) : IO Unit := do
  match args.filter (· != "--") with
  | ["--check-all"] => checkAll
  | [] =>
    for w in ["gomatī prakṛtya vrajati","gomatī prakṛtya pītvābhuktvāvrajati",
      "gomatī prakṛtya bhuktvābhuktvāvrajati","yavamatī prakṛtvā pāyaṃpāyaṃvrajati"] do
      report w
  | xs => report (String.intercalate " " xs)
