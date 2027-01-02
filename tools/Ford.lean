import Panini.Whole.FordJoined

open Panini.Whole FordSight FordScene

private def trial (i : Gomati.Item) (n : Nat) :=
  let e := FordSight.sample i
  match n with
  | 0 => e
  | 1 => {e with patient.count := 0}
  | 2 => {e with patient.count := 2}
  | 3 => {e with agent.count := 2}
  | 4 => {e with evidence.records := []}
  | 5 => {e with patient.id := e.agent.id}
  | _ => {e with agent.id := e.agent.id + 1}

private def checkAll : IO Unit := do
  let mut tests := 0
  let mut visible := 0
  let mut read := 0
  let mut hidden := 0
  for i in [Gomati.Item.cow,.tree,.barley] do
    for n in [:7] do
      let e := trial i n
      for (xs,changes) in [([river],true),([river,other],true),([river,river],true),
            ([other,river,other],true),([river,conventional],false),
            ([conventional,other,river],false),([conventional],false),([other],false),([],false)] do
        let prior := FordJoined.run false xs e
        let next := FordJoined.run true xs e
        let delta := FordJoined.extras xs e
        unless prior.all next.contains && delta.length == (if n == 0 && changes then 6 else 0) &&
            (n == 0 || next.isEmpty) do
          throw <| IO.userError "Incorrect set of additional spellings."
        if !delta.isEmpty then visible := visible + 1
        if next.length > prior.length && delta.isEmpty then hidden := hidden + 1
        for z in next do
          let some (j,b) := FordContact.read z
            | throw <| IO.userError s!"No analysis for {z}."
          unless i == j && (FordScene.stems true xs).contains (b ++ "a") &&
              (FordContact.read (z ++ "!")).isNone &&
              (FordContact.read (z.dropRight 1)).isNone do
            throw <| IO.userError s!"Incorrect inverse or failed rejection for {z}."
          read := read + 1
        tests := tests + 1
  unless tests == 189 && visible == 12 && hidden == 6 && read == 270 do
    throw <| IO.userError s!"Test counts changed {tests} {visible} {hidden} {read}."
  IO.println s!"Checked {tests} comparisons. {visible} gained six forms, {hidden} gained derivations only. Read {read} outputs and rejected {2 * read} alterations."

def main (args : List String) : IO Unit := do
  if args.contains "--check-all" then return ← checkAll
  let e := FordSight.sample .cow
  IO.println "Constructed example with a non-name river crossing"
  for w in FordSight.run true [river] e do
    IO.println s!"  {w.1} + {w.2.1} + {w.2.2}"
  for z in FordJoined.extras [river] e do IO.println s!"  {z}"
  IO.println "If a conventional name is also available"
  let rivals := [river,conventional]
  for b in [false,true] do
    let xs := FordJoined.run b rivals e
    let reading := if b then "Extended" else "Strict"
    IO.println s!"  {reading} reading gives {xs.length} derivations, {xs.eraseDups.length} spellings."
