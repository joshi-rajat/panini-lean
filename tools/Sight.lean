import Panini.Whole.SightExamples

open Panini.Whole Sight

private def checkAll : IO Unit := do
  let mut inputs := 0
  let mut accepted := 0
  let mut both := 0
  let mut rejected := 0
  for e in [Event.see,.drink,.cross] do
    for m in [0,1,2,3,5] do
      for n in [0,1,2,3,5] do
        let p := pair m n
        let a := neuters m n
        for (base,neutral) in [(p,false),(a,true),({p with second := a.second},false)] do
          let x := {base with action := e}
          inputs := inputs + 1
          for side in [Side.first,.second] do
            let words := run x side
            if m == 0 || n == 0 then
              unless words.isEmpty do throw <| IO.userError "Accepted zero referents."
              rejected := rejected + 1
              continue
            let [w] := words | throw <| IO.userError "Expected exactly one sentence."
            let two := (m == 2 && n == 2) ||
              (neutral && ((m == 1 && n == 1) || (m >= 3 && n >= 3)))
            let expected := if two then [Side.first,.second] else [side]
            unless analyses x w == expected && reversible x == two do
              throw <| IO.userError s!"Incorrect roles for {repr w}."
            unless (analyses x (w.1,w.2.1,w.2.2 ++ "i")).isEmpty do
              throw <| IO.userError "Accepted an altered ending."
            accepted := accepted + 1
            if two then both := both + 1
  let x := pair 2 2
  let single := {x with second := {x.second with id := x.first.id}}
  let past := {x with time := {x.time with now := 8}}
  for y in [single,past] do
    for a in [Side.first,.second] do
      unless (run y a).isEmpty do throw <| IO.userError "Accepted a repeated ID or past event."
  unless inputs == 225 && accepted == 288 && both == 48 && rejected == 162 do
    throw <| IO.userError s!"Unexpected census {inputs} {accepted} {both} {rejected}."
  IO.println s!"Sight checked {inputs} inputs. Of {accepted} accepted role assignments, {both} allowed reversal. Rejected {rejected} zero-count assignments, 288 altered words and four identity or time controls."

private def report (x : Scene) : IO Unit := do
  for (f,s,v) in (run x .first ++ run x .second).eraseDups do
    let answer := match analyses x (f,s,v) with
      | [.first] => "first noun"
      | [.second] => "second noun"
      | [.first,.second] => "either noun"
      | _ => "no reading"
    IO.println s!"{f} {s} {v}    agent = {answer}"

def main (args : List String) : IO Unit := do
  match args.filter (· != "--") with
  | ["--check-all"] => checkAll
  | _ =>
    for x in [pair 1 1,pair 2 2,pair 3 3,neuters 1 5,neuters 3 5] do
      report x
