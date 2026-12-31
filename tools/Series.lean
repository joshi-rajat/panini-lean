import Panini.Whole.SightExamples
import Panini.Whole.QuenchSeries
open Panini.Whole Series Hearing
open Sight (Sentence)

private def third : Sentence := ("rājānau","bālau","tarataḥ")
private def wrong : Sentence := ("rājā","bālam","paśyataḥ")

private def joinedTests : IO Unit := do
  let mut tests := 0
  for n in [1,2,3,999] do
    for c in [DrinkGrade.Cue.place,.time] do
      let x := {Sight.pair n 1 with action := .drink}
      let [citation] := Sight.run x .first | throw <| IO.userError "Unexpected citation."
      let results := Quench.run x .first c
      unless results.length == (if n == 2 then 1 else 2) do
        throw <| IO.userError "Unexpected number of boundary treatments."
      for w in results do
        unless Quench.normalize w == citation && (Quench.parse w).map Prod.snd == Hearing.parse citation do
          throw <| IO.userError "Boundary reconstruction failed."
        tests := tests + 1
  let joined := ("rājā","bālam","pibatyatra")
  let badJoin := ("rājānau","bālau","pibataḥatra")
  unless (Quench.analyses joined [back]) == [(kingBoy,[.first,.second])] &&
      (Quench.analyses badJoin []).isEmpty &&
      (Quench.analyses dual [("rājānau","bālau","pibatotra")]).length == 8 do
    throw <| IO.userError "Unexpected joined and bare sequence."
  IO.println s!"Recovered {tests} verb and adverb junctions. Checked mixed sequences and a rejected pause spelling."

private def checkAll : IO Unit := do
  joinedTests
  let mut tests := 0
  for w in [outward,back,dual,third,wrong] do
    for u in [outward,back,dual,third,wrong] do
      let xs := [u,w]
      let result := quick w xs
      let full := explanations w xs
      unless result == full.length && full.eraseDups == full &&
          observed w (extra w xs) == observed w xs &&
          ((extra w xs).length ≤ 1 || result == 0) do
        throw <| IO.userError s!"Unexpected count for {repr (w :: xs)}"
      tests := tests + 1
  let long := List.replicate 999 third
  let bad := long ++ [outward]
  unless quick dual long == 2 ^ 1001 && quick dual bad == 0 &&
      quick outward [back] == 1 && quick outward [wrong] == 0 &&
      (extra dual long).isEmpty do
    throw <| IO.userError "Unexpected long or inconsistent series."
  IO.println s!"Series compared {tests} counts with full enumeration, counted two lexical pairs times 2^1000 histories, rejected a late contradiction."

private def showCount (w : Sentence) (ws : List Sentence) : IO Unit := do
  for a in w::ws do IO.println s!"  {a.1} {a.2.1} {a.2.2}"
  let w := Quench.normalize w
  let ws := ws.map Quench.normalize
  let vs := extra w ws
  let ps := observed w vs
  IO.println s!"Shared noun pairs {ps.length}, analyses {quick w ws}, representative clauses {vs.length + 1}."
  for p in ps do
    let entry : Nouns.Entry → String := fun
      | .ordinary stem .masc => stem ++ " (masculine)"
      | .ordinary stem .neuter => stem ++ " (neuter)"
      | .alternating r => Alternating.stem r
    IO.println s!"  {entry p.1.1} and {entry p.2.1}"
    if free p then
      IO.println "  Either group can act at every position."
    else
      let labels := (w::ws).map fun a =>
        if (roles p a).contains .first then "first" else "second"
      IO.println ("  Agent positions in order: " ++ String.intercalate ", " labels)

private def sentences : List String → Option (List Sentence)
  | [] => some []
  | a::b::c::l => (sentences l).map ((a,b,c) :: ·)
  | _ => none

def main (args : List String) : IO Unit := do
  match args.filter (· != "--") with
  | ["--check-all"] => checkAll
  | [] =>
    IO.println "Assume the same two groups in the same positions. Lexical candidates are predictions."
    showCount outward []
    showCount back []
    showCount outward [back]
    showCount dual [third]
    showCount outward [back,dual]
    showCount ("rājānau","bālau","pibatotra") [dual]
  | xs =>
    let some (w::ws) := sentences xs | throw <| IO.userError "Supply a nonempty sequence of three-word clauses."
    showCount w ws
