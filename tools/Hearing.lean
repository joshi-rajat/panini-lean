import Panini.Whole.SightExamples
import Panini.Whole.HearingDictionary
open Panini.Whole Hearing
open Sight (Side Sentence)
open Panini.Batch.B063 (Count)

private def census (m n : Nat) (e : Sight.Event) (both : Bool) : IO Nat := do
  let x := {Sight.pair m n with action := e}
  let mut total := 0
  for a in sides do
    let [w] := Sight.run x a | throw <| IO.userError "Unexpected number of outputs."
    let k := known book w
    let expected := if both then sides else [a]
    unless agents book w == expected && k.length == expected.length &&
        known (book ++ book) w == k && (known [] w).isEmpty do
      throw <| IO.userError s!"Dictionary mismatch at {repr w}."
    for r in parse w do
      unless (Sight.run (Hearing.sample r) r.agent).contains w do
        throw <| IO.userError "A reconstructed reading failed to generate the input."
      total := total + 1
    unless (parse (w.1,w.2.1,w.2.2 ++ "t")).isEmpty do
      throw <| IO.userError "An altered verb was recognized."
  return total

private def checkAll : IO Unit := do
  let mut total := 0
  for e in events do
    for m in [1,2,3,999] do
      for n in [1,2,3,999] do
        total := total + (← census m n e (m == 2 && n == 2))
  let one := ("mitram","apatyāni","paśyati")
  let many := ("mitram","apatyāni","paśyanti")
  let b : Book := [.ordinary "mitra" .neuter,.ordinary "apatya" .neuter]
  unless agents b one == [.first] && agents b many == [.second] &&
      (known book dual).length == 2 && (parse dual).length == 4 do
    throw <| IO.userError "Wrong number or noun identification."
  IO.println s!"Hearing replayed {total} readings of 96 generated triples with unknown entries. Duplicate, empty and restricted dictionaries checked."

private def label (g : Group) : String :=
  let k := match g.2 with
    | .sg => "one"
    | .du => "two"
    | .pl => "three or more"
  let entry := match g.1 with
    | .ordinary s .masc => s ++ " (masculine)"
    | .ordinary s .neuter => s ++ " (neuter)"
    | .alternating r => Alternating.stem r ++ " (alternating)"
  s!"{entry}, {k}"

private def explain (w : Sentence) (b : Option Book := none) : IO Unit := do
  let rs := match b with
    | some l => known l w
    | none => parse w
  IO.println s!"{w.1} {w.2.1} {w.2.2}    {rs.length} readings"
  for r in rs do
    let a := if r.agent == .first then "first" else "second"
    IO.println s!"  {label r.first} · {label r.second} · {a} noun is agent"

def main (args : List String) : IO Unit := do
  match args.filter (· != "--") with
  | ["--check-all"] => checkAll
  | [u,v,w] =>
    IO.println "Possible spellings only. Entries have not been checked against a dictionary."
    explain (u,v,w)
  | [] =>
    IO.println "With the spelling guard alone"
    explain dual
    IO.println "With the two-entry dictionary"
    explain dual (some book)
  | _ => throw <| IO.userError "Supply three space-separated citation words."
