import Panini.Whole.VipsaExamples

open Panini Whole.Vipsa Examples

private def choices {α : Type} : List α → List (List α)
  | [] => [[]]
  | v :: vs =>
    let tail := choices vs
    tail ++ tail.map (v :: ·)

private def checkAll : IO Unit := do
  let targets := [0,1,2]
  let domain := [beautiful,again].flatMap fun k => targets.map (k,·)
  let mut inputs := 0
  let mut paths := 0
  let mut several := 0
  for records in choices domain do
    let x : Scene := ⟨targets,records⟩
    let expected := [beautiful,again].filter fun k => targets.all fun i => records.contains (k,i)
    for (q,w) in [(village,"grāmogrāmoramaṇīyaḥ"),(district,"janapadojanapadoramaṇīyaḥ")] do
      let y := {q with situation := x}
      let r := run true y
      let readings := parse x w
      unless r.length == expected.length && readings.length == expected.length &&
          (grammar false).outputs y == (r.map Prod.snd) &&
          r.all (fun (p,z) => z == w && expected.contains p.key &&
            readings.contains (p.key,q.stem) && p.pair.lower == List.replicate q.tones.length .anudatta) &&
          (parse x (w ++ "!")).isEmpty do
        throw <| IO.userError s!"Context or spelling mismatch at {w}."
      inputs := inputs + 1
      paths := paths + r.length
      if r.length > 1 then several := several + 1
  for n in List.range 33 do
    let w := Grid.word n
    let pairs := scan w
    unless w.data.length == 4*n + 3 && pairs.length == n &&
        (List.range n).all (fun i => pairs.contains (Grid.stem i,Grid.stem (Grid.rest n i))) &&
        (scan (w ++ "!")).isEmpty do
      throw <| IO.userError s!"Incorrect cut count at n = {n}."
  unless inputs == 128 && paths == 32 && several == 2 do
    throw <| IO.userError s!"Unexpected totals {inputs}, {paths}, {several}."
  IO.println s!"Checked {inputs} distributive requests, {paths} histories, {several} with coincident displays. Tested all 33 cut bounds through 131 letters."

def main (args : List String) : IO Unit := do
  if args.contains "--check-all" then checkAll
  else
    let words := args.filter (· != "--")
    let defaults := ["grāmogrāmoramaṇīyaḥ","janapadojanapadoramaṇīyaḥ",Grid.word 3]
    IO.println "Spelling candidates only. The last default string is synthetic."
    for w in (if words.isEmpty then defaults else words) do
      IO.println s!"{w}    {capacity w} possible slots"
      for (s,t) in scan w do
        IO.println s!"  subject {s}    predicate {t}"
