import Panini.Whole.DeclTwinCount

/-!
Check the joint reader against a direct comparison of the actor
identities in every unfiltered report on short texts. On long texts,
look up selected ranks without constructing all readings.
-/
open Panini.Whole
open DeclTwinChain
open DeclPitchActor (scene)
open DeclInfer (trial)
open Clue

def actors (r : DeclChain.Report) := (DeclPitchReport.parts r).map Prod.fst

def compatible : List Nat → List Clue → Bool
  | [_],[] => true
  | a :: b :: rest,c :: cs =>
    (match c with
    | .same => a == b
    | .different => a != b
    | .either => true) && compatible (b :: rest) cs
  | _,_ => false

private def baseline (n u : Nat) :=
  DeclChain.read (trial u) true scene (List.replicate n next)

private def short (cs : List Clue) (u : Nat) (showRows : Bool)
    (raw : List DeclChain.Report := baseline cs.length u) : IO Unit := do
  let block := DeclAdjacent.build (trial u) true scene (chain cs)
  let filtered := raw.filter fun r => compatible (actors r) cs
  unless block.1 == filtered.length && (block.2 block.1).isNone do
    throw (IO.userError "Unexpected number of interpretations")
  for j in [0:block.1] do
    unless block.2 j == filtered[j]? do
      throw (IO.userError s!"Rank {j} disagrees with direct comparison")
  let m := cs.count .either
  for k in [7,8] do
    let n := (filtered.filter fun r => (actors r).getLast? == some k).length
    let expected := if u == 4 then 2^m else if m > 0 then 2^(m-1)
        else if (cs.count .different % 2 == 1) == (u == k) then 1 else 0
    unless n == expected do throw (IO.userError "Unexpected last actor count")
  if showRows then
    IO.println s!"With earlier traveller {u}, possible actors in order: {filtered.map actors}"

private def long (cs : List Clue) (u : Nat) : IO Unit := do
  let block := DeclAdjacent.build (trial u) true scene (chain cs)
  let expected := 2^(cs.count .either + (u == 4).toNat)
  unless block.1 == expected && (block.2 expected).isNone do
    throw (IO.userError "Inconsistent large index")
  for i in [0,expected/2,expected-1] do
    let some r := block.2 i | throw (IO.userError "Missing reading")
    let ids := actors r
    unless compatible ids cs && ids.head? != some u do
      throw (IO.userError "Incompatible sequence")
    if cs.count .either == 0 then
      let a := ids.head?.getD 0
      let b := if (cs.count .different % 2 == 1) then 15-a else a
      unless ids.getLast? == some b do throw (IO.userError "Incorrect final actor")
  let noun := if expected == 1 then "reading" else "readings"
  IO.println s!"{cs.length} pairs, {cs.count .either} inconclusive, {expected} {noun}."

def main (args : List String) : IO Unit := do
  if args.contains "--check-all" then
    let mut rows : List (List Clue) := [[]]
    let mut checked := 0
    for n in [0:4] do
      for u in [4,7,8] do
        let raw := baseline n u
        for cs in rows do
          short cs u false raw
          checked := checked + 1
      rows := rows.flatMap fun cs => [same :: cs,different :: cs,either :: cs]
    IO.println s!"Compared {checked} short inputs against all unfiltered readings."
    let cs := (List.replicate 64 [different,same]).flatten ++ [different]
    long cs 4
    long cs 7
    long ((List.replicate 64 [different,either]).flatten) 4
  else
    IO.println "7 and 8 have the same name. The earlier traveller cannot be the first actor."
    IO.println "First a change, then the same actor."
    short [different,same] 4 true
    short [different,same] 7 true
    IO.println "Now leave the second comparison open."
    short [different,either] 7 true
