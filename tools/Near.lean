import Panini.Whole.NearExamples

open Panini Whole Whole.Near Whole.Near.Examples

private def grid : List Context :=
  [above,on,below].flatMap fun i =>
  [Certified.Repetition.Nearness.spatial,.temporal,.verticalOnly,.other].flatMap fun intent =>
  [Manner.mk none none false,verse,across,yajus].flatMap fun m =>
  [Nouns.Entry.ordinary "grāma" .masc,.ordinary "nagara" .neuter,
    .ordinary "bhava" .masc,.ordinary "phala" .neuter,.alternating (.anStem .king),
    .alternating (.inStem .churn),.ordinary "ga!" .masc].flatMap fun noun =>
  [0,1,2,99].flatMap fun k =>
  [⟨{i with intent := intent},m,true,noun,k⟩]

private def checkAll : IO Unit := do
  let mut inputs := 0
  let mut passed := 0
  let mut forms := 0
  let mut firsts := 0
  for q in grid do
    let ys := run false q
    if !ys.isEmpty then passed := passed + 1
    unless ((grammar true).outputs q) == (ys.map Prod.snd) &&
        (run false {q with supplement := false}).isEmpty do
      throw <| IO.userError "Inconsistent evaluation order or supplement test."
    for (p,z) in ys do
      let readings := parse q.particle q.manner true z
      unless splitAt z == some (p.mode,p.noun) &&
          readings.any (fun (v,e,n) =>
            v == p.mode && e == q.noun && Integration.NumberCase.number? q.count == some n) &&
          (parse q.particle q.manner true (z ++ "!")).isEmpty do
        throw <| IO.userError "Missing analysis or bad suffix accepted."
      if readings.length > 1 then firsts := firsts + 1
      forms := forms + 1
    inputs := inputs + 1
  unless inputs == 1344 && passed == 360 && forms == 600 do
    throw <| IO.userError s!"Unexpected totals {inputs}, {passed}, {forms}."
  IO.println s!"Checked {inputs} contexts with and without the supplement, {passed} productive, {forms} output checks, {firsts} with more than one noun analysis."

def main (args : List String) : IO Unit := do
  if args.contains "--check-all" then checkAll
  else
    for q in [village above,village on,city,{city with manner := yajus}] do
      for (p,w) in run false q do
        let rs := parse q.particle q.manner true w
        IO.println s!"{w}    {p.mode.text} | {p.noun}    {rs.length} noun readings"
